/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.PoissonCauchyKernel
public import Mathlib.Analysis.Normed.Group.Tannery
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsSurjective
public import CliffordAnalysis.Spherical.SphereLebesguePoint

/-!
# Cone limits of the Poisson integral at Lebesgue points

[BVA89, Theorem 2.12]: for `F` integrable on `S^{m−1}`, `m ≥ 2`, and `ξ` a Lebesgue point of `F`,
the normalized Poisson integral `ω⁻¹ P[F](x)` tends to `F(ξ)` as `x → ξ` inside every cone
`|ξ − x| < C(1 − |x|)`, `C > 1` (`tendsto_ballPoissonIntegral_cone`); and [BVA89, Theorem 3.6]: for
`F ∈ L⁺` the Poisson integral is monogenic in the ball and has these cone limits at almost every
point (`smoothMonogenicOnNhd_and_ae_tendsto_ballPoissonIntegral`).

## The argument

* **Caps are small**: `σ(|η − ξ| < t) ≤ c t^{m−1}` (`exists_sphereMeasure_cap_le`), from polar
  coordinates on the shell `1 − t < |x| < 1` over the cap (`volume_real_sphereShell`), which lies
  in `B(ξ, 2t)`.
* **The kernel in the cone**: `P(x, η) ≤ 2(2 + C)^m ρ/(ρ + |η − ξ|)^m`, `ρ = 1 − |x|`, since
  `ρ + |η − ξ| ≤ (2 + C)|η − x|` (`poisson_le_cone`); `ω⁻¹ ∫ P(x, η) dσ(η) = 1`
  (`integral_poisson_eq`).
* **Dyadic caps**: `ρ/(ρ + d)^m ≤ 2^m ∑ⱼ 2^{−j} (2^j ρ)^{1−m} 1_{d < 2^j ρ}`
  (`div_add_pow_le_tsum`), so the integral of `|F − F(ξ)|` against the kernel is at most
  `2^m ∑ⱼ 2^{−j} s(2^j ρ)` with `s(t) = t^{1−m} ∫_{|η−ξ|<t} |F − F(ξ)| ≤ c · (average)`, which
  tends to `0` with `ρ` term by term and under a summable bound (`tendsto_integral_cone_kernel`).
* **The Cauchy integral is monogenic in the ball** (`smoothMonogenicOnNhd_ballCauchyIntegral`):
  it is `−ω ⟨T, E(x − ·)⟩` for the functional `T u = ∫ u(η) η F(η) dσ(η)`, an indicatrix
  functional on the ball (`AnalyticFunctional/AnalyticFunctionalsSurjective.lean`), and `P[F] = C[F]`
  there for `F ∈ L⁺` ([BVA89, Theorem 3.5]).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## Caps are small -/

/-- The shell `1 − t < |x| < 1` over a set `A` of the sphere, read through `x ↦ x/|x|`. -/
def sphereShell (t : ℝ) (A : Set (unitSphere m)) : Set 𝔼 :=
  {x | 1 - t < ‖x‖ ∧ ‖x‖ < 1 ∧ ∃ h : ‖x‖⁻¹ • x ∈ unitSphere m, (⟨‖x‖⁻¹ • x, h⟩ : unitSphere m) ∈ A}

/-- **Polar coordinates on a shell**: `|{1 − t < |x| < 1, x/|x| ∈ A}| = σ(A) (1 − (1 − t)^m)/m`. -/
theorem volume_real_sphereShell (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {A : Set (unitSphere m)} (hA : MeasurableSet A) :
    (volume : Measure 𝔼).real (sphereShell t A) =
      (sphereMeasure m).real A * ((1 - (1 - t) ^ m) / m) := by
  set f : 𝔼 → 𝔼 := fun x => ‖x‖⁻¹ • x
  have hf : Measurable f := (measurable_norm.inv).smul measurable_id
  have hT : sphereShell t A = {x | 1 - t < ‖x‖} ∩ {x | ‖x‖ < 1} ∩
      f ⁻¹' (Subtype.val '' A) := by
    ext x
    simp only [sphereShell, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_image, f]
    constructor
    · rintro ⟨h1, h2, h3, hx⟩
      exact ⟨⟨h1, h2⟩, ⟨_, hx, rfl⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨η, hη, he⟩⟩
      refine ⟨h1, h2, he ▸ η.2, ?_⟩
      have heq : (⟨‖x‖⁻¹ • x, he ▸ η.2⟩ : unitSphere m) = η := Subtype.ext he.symm
      rw [heq]
      exact hη
  have hSm : MeasurableSet (sphereShell t A) := by
    rw [hT]
    exact ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)).inter
      (hf (MeasurableSet.subtype_image isClosed_sphere.measurableSet hA))
  have hSsub : sphereShell t A ⊆ ball 0 1 := fun x hx => by
    rw [mem_ball, dist_zero_right]; exact hx.2.1
  have hint : Integrable ((sphereShell t A).indicator (1 : 𝔼 → ℝ)) :=
    (integrable_indicator_iff hSm).2 ((integrableOn_const (measure_ball_lt_top.ne)).mono_set hSsub)
  have hm0 : 0 < m := hm
  rw [← integral_indicator_one hSm, integral_eq_integral_Ioi_sphere hm0 hint]
  have hinner : ∀ r ∈ Ioi (0 : ℝ), r ^ (m - 1) • ∫ ω, (sphereShell t A).indicator (1 : 𝔼 → ℝ)
      (r • (ω : 𝔼)) ∂sphereMeasure m =
      (Ioo (1 - t) 1).indicator (fun r => r ^ (m - 1)) r * (sphereMeasure m).real A := by
    intro r hr
    have hr0 : 0 < r := hr
    have hpt : ∀ ω : unitSphere m, (sphereShell t A).indicator (1 : 𝔼 → ℝ) (r • (ω : 𝔼)) =
        (Ioo (1 - t) 1).indicator 1 r * A.indicator 1 ω := by
      intro ω
      have hn : ‖r • (ω : 𝔼)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_coe_unitSphere, mul_one]
      have hdir : ‖r • (ω : 𝔼)‖⁻¹ • (r • (ω : 𝔼)) = ω := by
        rw [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      by_cases hrI : r ∈ Ioo (1 - t) 1
      · by_cases hωA : ω ∈ A
        · have hmem : r • (ω : 𝔼) ∈ sphereShell t A := by
            refine ⟨by rw [hn]; exact hrI.1, by rw [hn]; exact hrI.2, (by simpa only [hdir] using ω.2), ?_⟩
            have heq : (⟨‖r • (ω : 𝔼)‖⁻¹ • (r • (ω : 𝔼)), (by simpa only [hdir] using ω.2)⟩ : unitSphere m) = ω :=
              Subtype.ext hdir
            rw [heq]
            exact hωA
          simp [indicator_of_mem hmem, indicator_of_mem hrI, indicator_of_mem hωA]
        · have hmem : r • (ω : 𝔼) ∉ sphereShell t A := fun h => hωA (by
            obtain ⟨_, _, h3, hx⟩ := h
            have heq : (⟨‖r • (ω : 𝔼)‖⁻¹ • (r • (ω : 𝔼)), h3⟩ : unitSphere m) = ω :=
              Subtype.ext hdir
            rwa [heq] at hx)
          simp [indicator_of_notMem hmem, indicator_of_notMem hωA]
      · have hmem : r • (ω : 𝔼) ∉ sphereShell t A := fun h => hrI (by
          obtain ⟨h1, h2, _⟩ := h
          rw [hn] at h1 h2
          exact ⟨h1, h2⟩)
        simp [indicator_of_notMem hmem, indicator_of_notMem hrI]
    simp only [hpt, integral_const_mul, integral_indicator_one hA, smul_eq_mul]
    by_cases hrI : r ∈ Ioo (1 - t) 1
    · simp [indicator_of_mem hrI]
    · simp [indicator_of_notMem hrI]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
    setIntegral_indicator measurableSet_Ioo,
    show Ioi (0 : ℝ) ∩ Ioo (1 - t) 1 = Ioo (1 - t) 1 by
      rw [inter_eq_right]; intro r hr; exact (show (0 : ℝ) < 1 - t by linarith).trans hr.1,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), integral_pow,
    Nat.sub_add_cancel hm, one_pow, mul_comm]
  push_cast [Nat.cast_sub hm]
  ring

/-- **The measure of a cap**: `σ(|η − ξ| < t) ≤ c t^{m−1}`, `m ≥ 1`. -/
theorem exists_sphereMeasure_cap_le (hm : 1 ≤ m) : ∃ c : ℝ, ∀ (ξ : unitSphere m) (t : ℝ), 0 < t →
    (sphereMeasure m).real {η : unitSphere m | ‖(η : 𝔼) - ξ‖ < t} ≤ c * t ^ (m - 1) := by
  set V := (volume : Measure 𝔼).real (ball 0 1)
  set ω := (sphereMeasure m).real univ
  refine ⟨(m : ℝ) * V * 2 ^ m + ω * 2 ^ (m - 1), fun ξ t ht => ?_⟩
  set A := {η : unitSphere m | ‖(η : 𝔼) - ξ‖ < t}
  have hV : 0 ≤ V := measureReal_nonneg
  have hω : 0 ≤ ω := measureReal_nonneg
  have hσA : (sphereMeasure m).real A ≤ ω := measureReal_mono (subset_univ _)
  by_cases ht1 : 1 / 2 < t
  · calc (sphereMeasure m).real A ≤ ω := hσA
      _ ≤ ω * (2 * t) ^ (m - 1) :=
          le_mul_of_one_le_right hω (one_le_pow₀ (by linarith))
      _ = ω * 2 ^ (m - 1) * t ^ (m - 1) := by rw [mul_pow]; ring
      _ ≤ ((m : ℝ) * V * 2 ^ m + ω * 2 ^ (m - 1)) * t ^ (m - 1) := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  · push Not at ht1
    have hAm : MeasurableSet A := (isOpen_lt (by fun_prop) continuous_const).measurableSet
    have hshell := volume_real_sphereShell hm ht (by linarith) hAm
    -- the shell lies in `B(ξ, 2t)`
    have hsub : sphereShell t A ⊆ ball (ξ : 𝔼) (2 * t) := by
      rintro x ⟨h1, h2, h3, hx⟩
      have hx0 : 0 < ‖x‖ := by linarith
      have hd : ‖x - ‖x‖⁻¹ • x‖ = 1 - ‖x‖ := by
        rw [show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos]; exact one_le_inv_iff₀.2 ⟨hx0, h2.le⟩),
          neg_sub, sub_mul, inv_mul_cancel₀ hx0.ne', one_mul]
      have hA' : ‖‖x‖⁻¹ • x - ξ‖ < t := hx
      rw [mem_ball, dist_eq_norm]
      calc ‖x - ξ‖ ≤ ‖x - ‖x‖⁻¹ • x‖ + ‖‖x‖⁻¹ • x - ξ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 2 * t := by rw [hd]; linarith
    have hball : (volume : Measure 𝔼).real (ball (ξ : 𝔼) (2 * t)) = (2 * t) ^ m * V := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
      rfl
    have hle : (volume : Measure 𝔼).real (sphereShell t A) ≤ (2 * t) ^ m * V := by
      rw [← hball]
      exact measureReal_mono hsub (measure_ball_lt_top).ne
    have hlow : t ≤ 1 - (1 - t) ^ m := by
      have : (1 - t) ^ m ≤ 1 - t := pow_le_of_le_one (by linarith) (by linarith) (by omega)
      linarith
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [hshell] at hle
    have hσ : (sphereMeasure m).real A * t ≤ (m : ℝ) * ((2 * t) ^ m * V) := by
      have h1 : (sphereMeasure m).real A * t ≤ (sphereMeasure m).real A * (1 - (1 - t) ^ m) :=
        mul_le_mul_of_nonneg_left hlow measureReal_nonneg
      have h2 : (sphereMeasure m).real A * (1 - (1 - t) ^ m) = m *
          ((sphereMeasure m).real A * ((1 - (1 - t) ^ m) / m)) := by field_simp
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hle hm0.le)
    have hpow : (2 * t) ^ m = 2 ^ m * t * t ^ (m - 1) := by
      rw [mul_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    rw [hpow] at hσ
    have hσ' : (sphereMeasure m).real A ≤ (m : ℝ) * V * 2 ^ m * t ^ (m - 1) := by
      have := (le_div_iff₀ ht).2 hσ
      calc (sphereMeasure m).real A ≤ (m : ℝ) * (2 ^ m * t * t ^ (m - 1) * V) / t := this
        _ = (m : ℝ) * V * 2 ^ m * t ^ (m - 1) := by field_simp
    calc (sphereMeasure m).real A ≤ (m : ℝ) * V * 2 ^ m * t ^ (m - 1) := hσ'
      _ ≤ ((m : ℝ) * V * 2 ^ m + ω * 2 ^ (m - 1)) * t ^ (m - 1) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)

/-! ## Dyadic caps -/

/-- **The kernel by dyadic caps**: `ρ/(ρ + d)^{k+1} ≤ 2^{k+1} ∑ⱼ 2^{−j} (2^j ρ)^{−k} 1_{d < 2^j ρ}`. -/
theorem div_add_pow_le_tsum (k : ℕ) {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) :
    Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ *
      (Iio (2 ^ j * ρ)).indicator 1 d) ∧
    ρ / (ρ + d) ^ (k + 1) ≤ 2 ^ (k + 1) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ *
      (Iio (2 ^ j * ρ)).indicator 1 d := by
  set T : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ * (Iio (2 ^ j * ρ)).indicator 1 d
  have hT0 : ∀ j, 0 ≤ T j := fun j => by
    simp only [T]; refine mul_nonneg (by positivity) ?_
    by_cases h : d ∈ Iio (2 ^ j * ρ) <;> simp [h]
  have hTle : ∀ j, T j ≤ (1 / 2 : ℝ) ^ j * (ρ ^ k)⁻¹ := fun j => by
    simp only [T]
    have h1 : ((2 ^ j * ρ) ^ k)⁻¹ ≤ (ρ ^ k)⁻¹ := by
      gcongr
      exact le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
    have h2 : (Iio (2 ^ j * ρ)).indicator (1 : ℝ → ℝ) d ≤ 1 := by
      by_cases h : d ∈ Iio (2 ^ j * ρ) <;> simp [h]
    calc (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ * (Iio (2 ^ j * ρ)).indicator 1 d
        ≤ (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ j * (ρ ^ k)⁻¹ := by rw [mul_one]; gcongr
  have hsum : Summable T :=
    Summable.of_nonneg_of_le hT0 hTle ((summable_geometric_two).mul_right _)
  refine ⟨hsum, ?_⟩
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  by_cases hdρ : d < ρ
  · have hT : T 0 = (ρ ^ k)⁻¹ := by
      simp [T, show d ∈ Iio ρ from hdρ]
    calc ρ / (ρ + d) ^ (k + 1) ≤ ρ / ρ ^ (k + 1) := by
          gcongr; linarith
      _ = (ρ ^ k)⁻¹ := by rw [pow_succ]; field_simp
      _ ≤ 2 ^ (k + 1) * (ρ ^ k)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = 2 ^ (k + 1) * T 0 := by rw [hT]
      _ ≤ 2 ^ (k + 1) * ∑' j, T j := by gcongr; exact hsum.le_tsum 0 fun j _ => hT0 j
  · push Not at hdρ
    obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near (show 1 ≤ d / ρ by rwa [le_div_iff₀ hρ, one_mul])
      (by norm_num : (1 : ℝ) < 2)
    have hdN : d < 2 ^ (N + 1) * ρ := by rwa [div_lt_iff₀ hρ] at hN2
    have hNd : 2 ^ N * ρ ≤ d := by rwa [le_div_iff₀ hρ] at hN1
    have hT : T (N + 1) = (1 / 2 : ℝ) ^ (N + 1) * ((2 ^ (N + 1) * ρ) ^ k)⁻¹ := by
      simp [T, show d ∈ Iio (2 ^ (N + 1) * ρ) from hdN]
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    calc ρ / (ρ + d) ^ (k + 1) ≤ ρ / (2 ^ N * ρ) ^ (k + 1) := by
          gcongr; linarith
      _ = 2 ^ (k + 1) * ((1 / 2 : ℝ) ^ (N + 1) * ((2 ^ (N + 1) * ρ) ^ k)⁻¹) := by
          have h : ((1 : ℝ) / 2) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
          field_simp
          linear_combination (-(ρ * ρ ^ k * 2 ^ (N * k) * 2 ^ k)) * h
      _ = 2 ^ (k + 1) * T (N + 1) := by rw [hT]
      _ ≤ 2 ^ (k + 1) * ∑' j, T j := by gcongr; exact hsum.le_tsum (N + 1) fun j _ => hT0 j

/-- **The cone kernel at a Lebesgue point**: for `g ≥ 0` integrable on `S^{m−1}`, `m ≥ 2`, whose
averages over the caps `|η − ξ| < δ` tend to `0`, `∫ ρ/(ρ + |η − ξ|)^m g(η) dσ(η) → 0` as
`ρ → 0⁺`. -/
theorem tendsto_integral_cone_kernel (hm : 2 ≤ m) {g : unitSphere m → ℝ} (hg0 : ∀ u, 0 ≤ g u)
    (hg : Integrable g (sphereMeasure m)) {ξ : unitSphere m}
    (hA : Tendsto (fun δ : ℝ => ((sphereMeasure m).real {η : unitSphere m | ‖(η : 𝔼) - ξ‖ < δ})⁻¹ *
      ∫ η in {η : unitSphere m | ‖(η : 𝔼) - ξ‖ < δ}, g η ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ : ℝ => ∫ u, ρ / (ρ + ‖(u : 𝔼) - ξ‖) ^ m * g u ∂sphereMeasure m) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set σ := sphereMeasure (k + 1)
  set B : ℝ → Set (unitSphere (k + 1)) := fun t => {η | ‖(η : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖ < t}
  have hBm : ∀ t, MeasurableSet (B t) := fun t =>
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  set A : ℝ → ℝ := fun t => (σ.real (B t))⁻¹ * ∫ η in B t, g η ∂σ
  obtain ⟨c, hc⟩ := exists_sphereMeasure_cap_le (m := k + 1) (by omega)
  set s : ℝ → ℝ := fun t => ((t ^ k)⁻¹) * ∫ η in B t, g η ∂σ
  have hA0 : ∀ t, 0 ≤ A t := fun t =>
    mul_nonneg (inv_nonneg.2 measureReal_nonneg) (setIntegral_nonneg (hBm t) fun u _ => hg0 u)
  have hint : ∀ t, ∫ η in B t, g η ∂σ = σ.real (B t) * A t := fun t => by
    by_cases h0 : σ.real (B t) = 0
    · rw [h0, zero_mul, setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 h0)]
    · simp only [A]; field_simp
  have hs0 : ∀ t, 0 < t → 0 ≤ s t := fun t ht =>
    mul_nonneg (by positivity) (setIntegral_nonneg (hBm t) fun u _ => hg0 u)
  have hsle : ∀ t, 0 < t → s t ≤ |c| * A t := fun t ht => by
    simp only [s]
    rw [hint t]
    have h1 : σ.real (B t) ≤ |c| * t ^ k := (hc ξ t ht).trans (by
      rw [show k + 1 - 1 = k by omega]; gcongr; exact le_abs_self c)
    calc (t ^ k)⁻¹ * (σ.real (B t) * A t) ≤ (t ^ k)⁻¹ * ((|c| * t ^ k) * A t) := by
          gcongr; exact hA0 t
      _ = |c| * A t := by field_simp
  have hslim : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t ht => hs0 t ht)
      (eventually_nhdsWithin_of_forall fun t ht => hsle t ht) ?_
    simpa using hA.const_mul |c|
  -- a uniform bound for `s`
  obtain ⟨t₀, ht₀, hA1⟩ : ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, A t < 1 := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hA.eventually (gt_mem_nhds one_pos))
    exact ⟨u, hu, fun t ht => hsub ht⟩
  set M := max |c| ((t₀ ^ k)⁻¹ * ∫ η, g η ∂σ)
  have hsM : ∀ t, 0 < t → s t ≤ M := fun t ht => by
    by_cases htt : t < t₀
    · exact (hsle t ht).trans ((mul_le_of_le_one_right (abs_nonneg c) (hA1 t ⟨ht, htt⟩).le).trans
        (le_max_left _ _))
    · push Not at htt
      refine le_trans ?_ (le_max_right _ _)
      simp only [s]
      exact mul_le_mul (inv_anti₀ (pow_pos ht₀ k) (pow_le_pow_left₀ ht₀.le htt k))
        (setIntegral_le_integral hg (Eventually.of_forall hg0))
        (setIntegral_nonneg (hBm t) fun u _ => hg0 u) (by positivity)
  -- the series
  set T : ℝ → ℕ → unitSphere (k + 1) → ℝ := fun ρ j u =>
    (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ *
      (Iio (2 ^ j * ρ)).indicator 1 ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖
  have hT0 : ∀ ρ j u, 0 ≤ T ρ j u := fun ρ j u => by
    simp only [T]
    by_cases h : ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖ ∈ Iio (2 ^ j * ρ)
    · rw [indicator_of_mem h]
      by_cases hρ : 0 ≤ ρ
      · exact mul_nonneg (mul_nonneg (by positivity)
          (inv_nonneg.2 (pow_nonneg (mul_nonneg (by positivity) hρ) k))) (by simp)
      · push Not at hρ
        have : 0 ≤ ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖ := norm_nonneg _
        have h' : ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖ < 2 ^ j * ρ := h
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]
    · rw [indicator_of_notMem h, mul_zero]
  have hTle : ∀ ρ, 0 < ρ → ∀ j u, T ρ j u ≤ (1 / 2 : ℝ) ^ j * (ρ ^ k)⁻¹ := fun ρ hρ j u => by
    simp only [T]
    have h1 : ((2 ^ j * ρ) ^ k)⁻¹ ≤ (ρ ^ k)⁻¹ := by
      gcongr
      exact le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
    have h2 : (Iio (2 ^ j * ρ)).indicator (1 : ℝ → ℝ) ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖ ≤ 1 := by
      by_cases h : ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖ ∈ Iio (2 ^ j * ρ) <;> simp [h]
    calc (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ *
          (Iio (2 ^ j * ρ)).indicator 1 ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖
        ≤ (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ j * (ρ ^ k)⁻¹ := by rw [mul_one]; gcongr
  have hTmeas : ∀ ρ j, Measurable (T ρ j) := fun ρ j =>
    measurable_const.mul (((measurable_const : Measurable (1 : ℝ → ℝ)).indicator measurableSet_Iio).comp
      (by fun_prop))
  have hTsum : ∀ ρ, 0 < ρ → ∀ u, Summable fun j => T ρ j u := fun ρ hρ u =>
    (div_add_pow_le_tsum k hρ (norm_nonneg ((u : EuclideanSpace ℝ (Fin (k + 1))) - ξ))).1
  have hTint : ∀ ρ j, ∫ u, T ρ j u * g u ∂σ = (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ) := fun ρ j => by
    have : (fun u => T ρ j u * g u) = fun u => ((1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹) *
        (B (2 ^ j * ρ)).indicator g u := by
      funext u
      simp only [T]
      by_cases h : ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖ < 2 ^ j * ρ
      · rw [indicator_of_mem (show _ ∈ Iio (2 ^ j * ρ) from h),
          indicator_of_mem (show u ∈ B (2 ^ j * ρ) from h), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem (show _ ∉ Iio (2 ^ j * ρ) from h),
          indicator_of_notMem (show u ∉ B (2 ^ j * ρ) from h)]
        simp
    rw [this, integral_const_mul, integral_indicator (hBm _)]
    simp only [s]; ring
  -- the bound by the series, for each `ρ > 0`
  have hbound : ∀ ρ, 0 < ρ → ∫ u, ρ / (ρ + ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖) ^ (k + 1) *
      g u ∂σ ≤ 2 ^ (k + 1) * ∑' j, (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ) := fun ρ hρ => by
    have hφmeas : Measurable fun u => ∑' j, T ρ j u :=
      measurable_of_tendsto_metrizable (f := fun N u => ∑ j ∈ Finset.range N, T ρ j u)
        (fun N => Finset.measurable_sum _ fun j _ => hTmeas ρ j)
        (tendsto_pi_nhds.2 fun u => (hTsum ρ hρ u).hasSum.tendsto_sum_nat)
    have hφle : ∀ u, ‖∑' j, T ρ j u‖ ≤ 2 * (ρ ^ k)⁻¹ := fun u => by
      rw [Real.norm_of_nonneg (tsum_nonneg fun j => hT0 ρ j u)]
      calc ∑' j, T ρ j u ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j * (ρ ^ k)⁻¹ :=
            (hTsum ρ hρ u).tsum_le_tsum (fun j => hTle ρ hρ j u)
              ((summable_geometric_two).mul_right _)
        _ = 2 * (ρ ^ k)⁻¹ := by rw [tsum_mul_right, tsum_geometric_two]
    have hFint : ∀ j, Integrable (fun u => T ρ j u * g u) σ := fun j =>
      hg.bdd_mul (hTmeas ρ j).aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hT0 ρ j u)]; exact hTle ρ hρ j u)
    have hFsum : Summable fun j => ∫ u, ‖T ρ j u * g u‖ ∂σ := by
      refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun u => norm_nonneg _)
        (fun j => ?_) ((summable_geometric_two).mul_right M)
      rw [show (fun u => ‖T ρ j u * g u‖) = fun u => T ρ j u * g u from
        funext fun u => Real.norm_of_nonneg (mul_nonneg (hT0 ρ j u) (hg0 u)), hTint]
      exact mul_le_mul_of_nonneg_left (hsM _ (by positivity)) (by positivity)
    have htsum := integral_tsum_of_summable_integral_norm hFint hFsum
    simp only [hTint] at htsum
    rw [htsum, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (by positivity) (hg0 u))
      ((hg.bdd_mul hφmeas.aestronglyMeasurable (Eventually.of_forall hφle)).const_mul (2 ^ (k + 1))
        |>.congr (Eventually.of_forall fun u => by simp only [tsum_mul_right]))
      (Eventually.of_forall fun u => ?_)
    have h := (div_add_pow_le_tsum k hρ (norm_nonneg ((u : EuclideanSpace ℝ (Fin (k + 1))) - ξ))).2
    simp only [tsum_mul_right]
    calc ρ / (ρ + ‖(u : EuclideanSpace ℝ (Fin (k + 1))) - ξ‖) ^ (k + 1) * g u
        ≤ 2 ^ (k + 1) * (∑' j, T ρ j u) * g u := mul_le_mul_of_nonneg_right h (hg0 u)
      _ = 2 ^ (k + 1) * ((∑' j, T ρ j u) * g u) := by ring
  -- the series tends to `0`
  have hser : Tendsto (fun ρ => ∑' j, (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun ρ j => (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ)) (g := fun _ => 0)
      ((summable_geometric_two).mul_right M) (fun j => ?_)
      (eventually_nhdsWithin_of_forall fun ρ hρ j => ?_)
    · simpa using h
    · have h2 : Tendsto (fun ρ : ℝ => 2 ^ j * ρ) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul ((2 : ℝ) ^ j) :
            Tendsto (fun ρ : ℝ => 2 ^ j * ρ) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) => by
            show 0 < 2 ^ j * ρ; positivity)
      simpa using (hslim.comp h2).const_mul ((1 / 2 : ℝ) ^ j)
    · have hρ' : (0 : ℝ) < ρ := hρ
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hs0 _ (by positivity)))]
      exact mul_le_mul_of_nonneg_left (hsM _ (by positivity)) (by positivity)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) =>
    integral_nonneg fun u => mul_nonneg (by positivity) (hg0 u))
    (eventually_nhdsWithin_of_forall fun ρ hρ => hbound ρ hρ) ?_
  simpa using hser.const_mul (2 ^ (k + 1))

/-! ## The Poisson kernel in a cone -/

local notation "𝔢" => euclideanSpaceEquiv m

theorem euclideanNorm_eq_norm_symm (x : EuclideanPoint m) : euclideanNorm x = ‖(𝔢).symm x‖ := by
  rw [← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]

theorem euclideanNormSq_eq_sq_norm_symm (x : EuclideanPoint m) :
    euclideanNormSq x = ‖(𝔢).symm x‖ ^ 2 := by
  rw [← sq_euclideanNorm, euclideanNorm_eq_norm_symm]

/-- **The Poisson kernel has integral `ω`**: `∫ (1 − |x|²)/|x − η|ᵐ dσ(η) = σ(S^{m−1})`, `|x| < 1`,
`m ≥ 2`. -/
theorem integral_poisson_eq (hm : 2 ≤ m) (η₀ : unitSphere m) {x : EuclideanPoint m}
    (hx : euclideanNormSq x < 1) :
    ∫ u, (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m ∂sphereMeasure m =
      (sphereMeasure m).real univ := by
  set X := (𝔢).symm x
  set r := ‖X‖
  have hr1 : r < 1 := by
    have h := euclideanNormSq_eq_sq_norm_symm x
    nlinarith [norm_nonneg X]
  obtain ⟨η, hη⟩ : ∃ η : unitSphere m, X = r • (η : 𝔼) := by
    by_cases hX : X = 0
    · exact ⟨η₀, by simp [r, hX]⟩
    · refine ⟨⟨r⁻¹ • X, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hX)]
      · show X = r • (r⁻¹ • X)
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hX), one_smul]
  have hω : 0 < (sphereMeasure m).real univ := sphereMeasure_real_univ_pos (by omega)
  have hpt : ∀ u : unitSphere m, (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m =
      (sphereMeasure m).real univ * poissonKernel m r u η := fun u => by
    have h1 : euclideanNorm (x - 𝔢 u) = ‖r • (u : 𝔼) - η‖ := by
      have h2 : euclideanNorm (x - 𝔢 u) = ‖r • (η : 𝔼) - u‖ := by
        rw [euclideanNorm_eq_norm_symm, map_sub, ContinuousLinearEquiv.symm_apply_apply, ← hη]
      rw [h2]
      have h3 : ‖r • (η : 𝔼) - u‖ ^ 2 = ‖r • (u : 𝔼) - η‖ ^ 2 := by
        rw [norm_smul_sub_sq_of_mem_unitSphere, norm_smul_sub_sq_of_mem_unitSphere, real_inner_comm]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
    rw [h1, euclideanNormSq_eq_sq_norm_symm, poissonKernel]
    field_simp
    rfl
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_poissonKernel hm η (by rwa [abs_of_nonneg (norm_nonneg _)]), mul_one]

/-- **The Poisson kernel in the cone** `|ξ − x| < C(1 − |x|)`:
`P(x, η) ≤ 2(2 + C)^m ρ/(ρ + |η − ξ|)^m`, `ρ = 1 − |x|`. -/
theorem poisson_le_cone {C : ℝ} (hC : 1 < C) {ξ : unitSphere m} (u : unitSphere m)
    {x : EuclideanPoint m} (hx : euclideanNorm (𝔢 ξ - x) < C * (1 - euclideanNorm x)) :
    (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m ≤
      2 * (2 + C) ^ m * ((1 - euclideanNorm x) /
        ((1 - euclideanNorm x) + ‖(u : 𝔼) - ξ‖) ^ m) := by
  set X := (𝔢).symm x
  have hxX : euclideanNorm x = ‖X‖ := euclideanNorm_eq_norm_symm x
  have hξX : euclideanNorm (𝔢 ξ - x) = ‖(ξ : 𝔼) - X‖ := by
    rw [euclideanNorm_eq_norm_symm, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have huX : euclideanNorm (x - 𝔢 u) = ‖(u : 𝔼) - X‖ := by
    rw [euclideanNorm_eq_norm_symm, map_sub, ContinuousLinearEquiv.symm_apply_apply, norm_sub_rev]
  rw [hxX, hξX] at hx
  rw [hxX, huX, euclideanNormSq_eq_sq_norm_symm]
  set ρ := 1 - ‖X‖
  have hρ : 0 < ρ := by
    have : 0 ≤ ‖(ξ : 𝔼) - X‖ := norm_nonneg _
    by_contra h; push Not at h; nlinarith
  have hu1 : ‖(u : 𝔼)‖ = 1 := norm_coe_unitSphere u
  have hξ1 : ‖(ξ : 𝔼)‖ = 1 := norm_coe_unitSphere ξ
  have hρu : ρ ≤ ‖(u : 𝔼) - X‖ := by
    have := norm_sub_norm_le (u : 𝔼) X
    simp only [ρ]; linarith
  have hd : ρ + ‖(u : 𝔼) - ξ‖ ≤ (2 + C) * ‖(u : 𝔼) - X‖ := by
    have h1 : ‖(u : 𝔼) - ξ‖ ≤ ‖(u : 𝔼) - X‖ + ‖X - ξ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev X] at h1
    nlinarith
  have hnum : 1 - ‖X‖ ^ 2 ≤ 2 * ρ := by
    have := norm_nonneg X; simp only [ρ]; nlinarith
  have hpos : 0 < ‖(u : 𝔼) - X‖ := hρ.trans_le hρu
  have hd0 : 0 < ρ + ‖(u : 𝔼) - ξ‖ := by positivity
  calc (1 - ‖X‖ ^ 2) / ‖(u : 𝔼) - X‖ ^ m ≤ 2 * ρ / ‖(u : 𝔼) - X‖ ^ m := by gcongr
    _ ≤ 2 * ρ / ((ρ + ‖(u : 𝔼) - ξ‖) / (2 + C)) ^ m := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        linarith
    _ = 2 * (2 + C) ^ m * (ρ / (ρ + ‖(u : 𝔼) - ξ‖) ^ m) := by
        rw [div_pow]; field_simp

/-! ## Cone limits -/

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- **[BVA89, Theorem 2.12]**: for `F` integrable on `S^{m−1}`, `m ≥ 2`, and `ξ` a Lebesgue point of
`F`, the normalized Poisson integral `ω⁻¹ P[F](x)` tends to `F(ξ)` as `x → ξ` inside the cone
`|ξ − x| < C(1 − |x|)`, for every `C > 1`. -/
theorem tendsto_ballPoissonIntegral_cone (hm : 2 ≤ m)
    {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (fun u => 𝔈 (F u)) (sphereMeasure m)) {ξ : unitSphere m}
    (hξ : Tendsto (fun δ : ℝ =>
      ((sphereMeasure m).real {η : unitSphere m | euclideanNorm (𝔢 η - 𝔢 ξ) < δ})⁻¹ *
        ∫ η in {η : unitSphere m | euclideanNorm (𝔢 η - 𝔢 ξ) < δ}, ‖𝔈 (F η) - 𝔈 (F ξ)‖
          ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0))
    {C : ℝ} (hC : 1 < C) :
    Tendsto (fun x => ((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x)
      (𝓝[{x | euclideanNorm (𝔢 ξ - x) < C * (1 - euclideanNorm x)}] (𝔢 ξ))
      (𝓝 (𝔈 (F ξ))) := by
  set σ := sphereMeasure m
  set ω := σ.real univ
  have hω : 0 < ω := sphereMeasure_real_univ_pos (by omega)
  set cone := {x : EuclideanPoint m | euclideanNorm (𝔢 ξ - x) < C * (1 - euclideanNorm x)}
  set g : unitSphere m → ℝ := fun η => ‖𝔈 (F η) - 𝔈 (F ξ)‖
  have hg0 : ∀ u, 0 ≤ g u := fun u => norm_nonneg _
  have hgi : Integrable g σ := (hF.sub (integrable_const _)).norm
  have hset : ∀ δ : ℝ, {η : unitSphere m | euclideanNorm (𝔢 η - 𝔢 ξ) < δ} =
      {η : unitSphere m | ‖(η : 𝔼) - ξ‖ < δ} := fun δ => by
    ext η
    simp only [mem_ofPred_eq, ← map_sub, euclideanNorm_euclideanSpaceEquiv]
  simp only [hset] at hξ
  have hlim := tendsto_integral_cone_kernel hm hg0 hgi hξ
  set K := 2 * (2 + C) ^ m
  have hρpos : ∀ x ∈ cone, 0 < 1 - euclideanNorm x := fun x hx => by
    have h0 : 0 ≤ euclideanNorm (𝔢 ξ - x) := Real.sqrt_nonneg _
    have hx' : euclideanNorm (𝔢 ξ - x) < C * (1 - euclideanNorm x) := hx
    by_contra h; push Not at h; nlinarith
  have hρ : Tendsto (fun x => 1 - euclideanNorm x) (𝓝[cone] (𝔢 ξ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall hρpos)
    have hc : Continuous fun x : EuclideanPoint m => 1 - euclideanNorm x :=
      continuous_const.sub continuous_euclideanNorm
    have h1 : 1 - euclideanNorm (𝔢 ξ) = 0 := by
      rw [euclideanNorm_euclideanSpaceEquiv, norm_coe_unitSphere, sub_self]
    exact (h1 ▸ hc.tendsto (𝔢 ξ)).mono_left nhdsWithin_le_nhds
  have hmain : ∀ x ∈ cone, ‖ω⁻¹ • ballPoissonIntegral F x - 𝔈 (F ξ)‖ ≤
      ω⁻¹ * K * ∫ u, (1 - euclideanNorm x) / ((1 - euclideanNorm x) + ‖(u : 𝔼) - ξ‖) ^ m * g u ∂σ := by
    intro x hx
    have hρx := hρpos x hx
    have hx1 : euclideanNormSq x < 1 := by
      rw [← sq_euclideanNorm]
      have h0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
      nlinarith
    set P : unitSphere m → ℝ := fun u => (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m
    have hne : ∀ u : unitSphere m, euclideanNorm (x - 𝔢 u) ≠ 0 := fun u h => by
      have h' : euclideanNorm (x - 𝔢 u) = ‖(𝔢).symm x - u‖ := by
        rw [euclideanNorm_eq_norm_symm, map_sub, ContinuousLinearEquiv.symm_apply_apply]
      rw [h', norm_eq_zero, sub_eq_zero] at h
      have := euclideanNorm_eq_norm_symm x
      rw [h, norm_coe_unitSphere] at this
      linarith
    have hPc : Continuous P := continuous_const.div
      ((continuous_euclideanNorm.comp (continuous_const.sub ((𝔢).continuous.comp
        continuous_subtype_val))).pow m) fun u => pow_ne_zero _ (hne u)
    have hP0 : ∀ u, 0 ≤ P u := fun u => div_nonneg (by linarith) (pow_nonneg (Real.sqrt_nonneg _) m)
    obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn hPc.continuousOn
    have hPF : Integrable (fun u => P u • 𝔈 (F u)) σ :=
      hF.bdd_smul MP hPc.aestronglyMeasurable (Eventually.of_forall fun u => hMP u (mem_univ u))
    have hPi : Integrable P σ := hPc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hid : ω⁻¹ • ballPoissonIntegral F x - 𝔈 (F ξ) =
        ω⁻¹ • ∫ u, P u • (𝔈 (F u) - 𝔈 (F ξ)) ∂σ := by
      simp only [smul_sub]
      rw [integral_sub hPF (hPi.smul_const _), integral_smul_const,
        integral_poisson_eq hm ξ hx1, smul_sub, smul_smul, inv_mul_cancel₀ hω.ne', one_smul]
      rfl
    set k : unitSphere m → ℝ := fun u =>
      (1 - euclideanNorm x) / ((1 - euclideanNorm x) + ‖(u : 𝔼) - ξ‖) ^ m
    have hkc : Continuous k := continuous_const.div
      ((continuous_const.add ((continuous_subtype_val.sub continuous_const).norm)).pow m)
      fun u => pow_ne_zero _ (by positivity)
    obtain ⟨Mk, hMk⟩ := isCompact_univ.exists_bound_of_continuousOn hkc.continuousOn
    have hkg : Integrable (fun u => k u * g u) σ :=
      hgi.bdd_mul hkc.aestronglyMeasurable (Eventually.of_forall fun u => hMk u (mem_univ u))
    have hPg : Integrable (fun u => P u * g u) σ :=
      hgi.bdd_mul hPc.aestronglyMeasurable (Eventually.of_forall fun u => hMP u (mem_univ u))
    rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hω.le), mul_assoc]
    gcongr
    calc ‖∫ u, P u • (𝔈 (F u) - 𝔈 (F ξ)) ∂σ‖ ≤ ∫ u, ‖P u • (𝔈 (F u) - 𝔈 (F ξ))‖ ∂σ :=
          norm_integral_le_integral_norm _
      _ = ∫ u, P u * g u ∂σ := by
          congr 1; funext u; rw [norm_smul, Real.norm_of_nonneg (hP0 u)]
      _ ≤ ∫ u, K * (k u * g u) ∂σ := by
          refine integral_mono hPg (hkg.const_mul K) fun u => ?_
          have h := poisson_le_cone hC u hx
          calc P u * g u ≤ K * k u * g u := mul_le_mul_of_nonneg_right h (hg0 u)
            _ = K * (k u * g u) := by ring
      _ = K * ∫ u, k u * g u ∂σ := integral_const_mul _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _)
    (eventually_nhdsWithin_of_forall hmain) ?_
  simpa using (hlim.comp hρ).const_mul (ω⁻¹ * K)

/-! ## The Cauchy integral is monogenic in the ball -/

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- `c f` is monogenic where `f` is, `c` real. -/
theorem SmoothMonogenicOnNhd.const_smul {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) (c : ℝ) :
    SmoothMonogenicOnNhd (fun x => c • f x) Ω := by
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ] at hf ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · have h : cliffordCoordinates (fun x => c • f x) = c • cliffordCoordinates f := by
      funext x; simp [cliffordCoordinates_apply]
    unfold CliffordSmoothOn at hf ⊢
    rw [h]; exact hf.1.const_smul c
  · have hd : DifferentiableAt ℝ (cliffordCoordinates f) x :=
      ((hf.1 x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    rw [smoothDirac_const_smul_apply hd, hf.2 hx, Pi.zero_apply, smul_zero]

section CauchyMonogenic

variable {n : ℕ}

/-- **The Cauchy integral of an integrable density is monogenic in the open unit ball**,
`n + 1 ≥ 2`: it is `−ω ⟨T, E(x − ·)⟩` for the functional `T u = ∫ u(η) η F(η) dσ(η)`, an analytic
functional on the indicatrices off compact subsets of the ball. -/
theorem smoothMonogenicOnNhd_ballCauchyIntegral (hn : 2 ≤ n + 1)
    {F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : Integrable (fun u => euclideanCliffordCoordinateEquiv (n + 1) (F u))
      (sphereMeasure (n + 1))) :
    SmoothMonogenicOnNhd (fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
      (ballCauchyIntegral F x)) {x | euclideanNormSq x < 1} := by
  set E := euclideanCliffordCoordinateEquiv (n + 1)
  set e := euclideanSpaceEquiv (n + 1)
  set ι := CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
  set σ := sphereMeasure (n + 1)
  set M := cliffordMulCoord (n + 1)
  set Ω : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  have hΩ : IsOpen Ω := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hsph : ∀ w : unitSphere (n + 1), e w ∉ Ω := fun w h => by
    have h' : euclideanNormSq (e w) < 1 := h
    rw [euclideanNormSq_euclideanSpaceEquiv] at h'
    exact lt_irrefl _ h'
  have hc : Continuous fun w : unitSphere (n + 1) => e (w : EuclideanSpace ℝ (Fin (n + 1))) :=
    e.continuous.comp continuous_subtype_val
  have hι : Continuous fun w : unitSphere (n + 1) => E (ι (e w)) :=
    (LinearMap.toContinuousLinearMap (E.toLinearMap ∘ₗ ι)).continuous.comp hc
  set T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) →
      EuclideanCliffordCoordinates (n + 1) := fun u => ∫ w, E (u (e w) * (ι (e w) * F w)) ∂σ
  have hcont : ∀ K ⊆ Ω, ∀ u, IsFantappieIndicatrix K u →
      Continuous fun w : unitSphere (n + 1) => E (u (e w) * ι (e w)) := by
    intro K hKΩ u hu
    have hu' : Continuous fun w : unitSphere (n + 1) => E (u (e w)) :=
      hu.1.continuousOn.comp_continuous hc fun w hw => hsph w (hKΩ hw)
    exact (M.continuous₂.comp₂ hu' hι).congr fun w => cliffordMulCoord_apply _ _
  have hint : ∀ K ⊆ Ω, ∀ u, IsFantappieIndicatrix K u →
      Integrable (fun w : unitSphere (n + 1) => E (u (e w) * (ι (e w) * F w))) σ :=
    fun K hKΩ u hu =>
    (integrable_cliffordMulCoord_of_continuous (hcont K hKΩ u hu) hF).congr
      (Eventually.of_forall fun w => by
        show M (E (u (e w) * ι (e w))) (E (F w)) = E (u (e w) * (ι (e w) * F w))
        rw [cliffordMulCoord_apply, mul_assoc])
  have hT : IsIndicatrixFunctional Ω T := by
    refine ⟨fun K _ hKΩ u v hu hv => ?_, fun K _ hKΩ u hu c => ?_, fun K hK hKΩ => ?_⟩
    · simp only [T, add_mul, map_add]
      exact integral_add (hint K hKΩ u hu) (hint K hKΩ v hv)
    · simp only [T]
      rw [← (M (E c)).integral_comp_comm (hint K hKΩ u hu)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [M, E, cliffordMulCoord_apply, mul_assoc]
    · set Q : Set (EuclideanPoint (n + 1)) := range fun w : unitSphere (n + 1) => e w
      have hQ : IsCompact Q := isCompact_range hc
      have hQK : Disjoint Q K := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, rfl⟩ hw
        exact hsph w (hKΩ hw)
      obtain ⟨Cι, hCι⟩ := isCompact_univ.exists_bound_of_continuousOn hι.continuousOn
      refine ⟨Q, hQ, hQK, ‖M‖ * (‖M‖ * |Cι|) * ∫ w, ‖E (F w)‖ ∂σ, by positivity,
        fun u hu B hB => ?_⟩
      have hbound : ∀ w : unitSphere (n + 1), ‖E (u (e w) * (ι (e w) * F w))‖ ≤
          ‖M‖ * (‖M‖ * |Cι|) * ‖E (F w)‖ * B := fun w => by
        have huB : ‖E (u (e w))‖ ≤ B := hB _ ⟨w, rfl⟩
        rw [← mul_assoc, show E (u (e w) * ι (e w) * F w) =
          M (M (E (u (e w))) (E (ι (e w)))) (E (F w)) by
            simp only [M, E, cliffordMulCoord_apply]]
        calc ‖M (M (E (u (e w))) (E (ι (e w)))) (E (F w))‖
            ≤ ‖M‖ * ‖M (E (u (e w))) (E (ι (e w)))‖ * ‖E (F w)‖ := M.le_opNorm₂ _ _
          _ ≤ ‖M‖ * (‖M‖ * B * |Cι|) * ‖E (F w)‖ := by
              gcongr
              exact (M.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left huB M.opNorm_nonneg)
                ((hCι w (mem_univ w)).trans (le_abs_self _)) (norm_nonneg _)
                (mul_nonneg M.opNorm_nonneg ((norm_nonneg _).trans huB)))
          _ = ‖M‖ * (‖M‖ * |Cι|) * ‖E (F w)‖ * B := by ring
      calc ‖T u‖ ≤ ∫ w, ‖E (u (e w) * (ι (e w) * F w))‖ ∂σ := norm_integral_le_integral_norm _
        _ ≤ ∫ w, ‖M‖ * (‖M‖ * |Cι|) * ‖E (F w)‖ * B ∂σ :=
            integral_mono (hint K hKΩ u hu).norm ((hF.norm.const_mul _).mul_const B) hbound
        _ = ‖M‖ * (‖M‖ * |Cι|) * (∫ w, ‖E (F w)‖ ∂σ) * B := by
            rw [integral_mul_const, integral_const_mul]
  obtain ⟨hC1, hD⟩ := cliffordContDiffOn_smoothDirac_eq_zero_of_isIndicatrixFunctional hn hΩ hT
  have hmono := smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn hΩ hC1 fun a ha => hD a ha
  have hω : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  refine (smoothMonogenicOnNhd_congr hΩ fun a ha => ?_).1
    (hmono.const_smul hΩ (-(sphereMeasure (n + 1)).real univ))
  have hker : ∀ z : EuclideanPoint (n + 1), fundamentalSolution (n + 1) z =
      (-((sphereMeasure (n + 1)).real univ)⁻¹ * (euclideanNorm z ^ (n + 1))⁻¹) • ι z := fun z => by
    have hz0 := euclideanNorm_nonneg z
    rw [fundamentalSolution, cauchyKernel_eq_smul_ι, ← sq_euclideanNorm,
      ← Real.rpow_natCast (euclideanNorm z) 2, ← Real.rpow_mul hz0,
      ← Real.rpow_natCast (euclideanNorm z) (n + 1), ← Real.rpow_neg hz0, smul_smul]
    congr 3
    push_cast
    ring
  have hT' : T (fun t => fundamentalSolution (n + 1) (a - t)) =
      (-((sphereMeasure (n + 1)).real univ)⁻¹) • ballCauchyIntegral F a := by
    simp only [T, ballCauchyIntegral, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hker, smul_mul_assoc, map_smul, smul_smul, mul_assoc]
    rw [euclideanNorm_sub_comm a]
  show (-(sphereMeasure (n + 1)).real univ) • E.symm (T fun t => fundamentalSolution (n + 1) (a - t)) =
    E.symm (ballCauchyIntegral F a)
  rw [hT', ← map_smul, smul_smul, neg_mul_neg, mul_inv_cancel₀ hω, one_smul]

end CauchyMonogenic

/-- **[BVA89, Theorem 3.6]**: for `F ∈ L⁺`, `m ≥ 2`, the normalized Poisson integral
`ω⁻¹ P[F]` is monogenic in the unit ball, and for every `C > 1` it tends to `F(ξ)` inside the cone
`|ξ − x| < C(1 − |x|)` at almost every `ξ ∈ S^{m−1}`: `P[F] = C[F]` in the ball
([BVA89, Theorem 3.5]), the Cauchy integral is monogenic there, almost every point is a Lebesgue
point ([BVA89, Theorem 2.7]) and at a Lebesgue point the cone limit is `F(ξ)`
([BVA89, Theorem 2.12]). -/
theorem smoothMonogenicOnNhd_and_ae_tendsto_ballPoissonIntegral (hm : 2 ≤ m)
    {F : unitSphere m → EuclideanCliffordAlgebra m} (hF : IsBallHardyPlus F) :
    SmoothMonogenicOnNhd
        (fun x => (𝔈).symm (((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x))
        {x | euclideanNormSq x < 1} ∧
      ∀ C : ℝ, 1 < C → ∀ᵐ ξ : unitSphere m ∂sphereMeasure m,
        Tendsto (fun x => ((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x)
          (𝓝[{x | euclideanNorm (𝔢 ξ - x) < C * (1 - euclideanNorm x)}] (𝔢 ξ))
          (𝓝 (𝔈 (F ξ))) := by
  refine ⟨?_, fun C hC => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hΩ : IsOpen {x : EuclideanPoint (n + 1) | euclideanNormSq x < 1} :=
      isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
    refine (smoothMonogenicOnNhd_congr hΩ fun x hx => ?_).1
      ((smoothMonogenicOnNhd_ballCauchyIntegral hm hF.1).const_smul hΩ
        ((sphereMeasure (n + 1)).real univ)⁻¹)
    show ((sphereMeasure (n + 1)).real univ)⁻¹ •
        (euclideanCliffordCoordinateEquiv (n + 1)).symm (ballCauchyIntegral F x) =
      (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x)
    rw [ballPoissonIntegral_eq_ballCauchyIntegral hF hx, map_smul]
  · filter_upwards [ae_tendsto_sphere_euclideanNorm_average hF.1] with ξ hξ
    exact tendsto_ballPoissonIntegral_cone hm hF.1 hξ hC

end CliffordAnalysis
