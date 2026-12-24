/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.SurfaceBounds

/-!
# Weakly singular integrals over the boundary of a smooth domain are continuous

For a smooth domain `Ω⁺ ⊂ ℝᵐ`, `m ≥ 2`, with surface measure `σ` on `∂Ω`, and a kernel
`F(x, ζ)` continuous off the diagonal for `ζ ∈ ∂Ω` with `‖F(x, ζ)‖ ≤ C‖x − ζ‖^{−α}` near the
diagonal, `0 ≤ α < m − 1`, every `F(x, ·)` is `σ`-integrable and `x ↦ ∫_{∂Ω} F(x, ζ) dσ(ζ)` is
continuous on all of `ℝᵐ`, across `∂Ω` as well (`integrable_and_continuous_integral_of_weaklySingular`):
the truncations `∫ φ(‖x − ζ‖/δ) F(x, ζ) dσ(ζ)`, `φ` a continuous cutoff vanishing on `[0, ½]`, are
continuous by dominated convergence and differ from the integral by at most
`C ∫_{B(x, δ)} ‖ζ − x‖^{−α} dσ = O(δ^{m−1−α})` uniformly in `x`
(`exists_setIntegral_ball_rpow_neg_le`). This is the continuity across `Γ` of the weakly singular
part of the Helmholtz Cauchy integral of [ABBDeSS12b, §4].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology MeasureTheory

namespace ClassicalAnalysis

namespace SmoothDomain

variable {m : ℕ} (D : SmoothDomain m)

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The cutoff `t ↦ min 1 (max 0 (2t − 1))`: `0` on `(−∞, ½]`, `1` on `[1, ∞)`. -/
private def cutoff (t : ℝ) : ℝ := min 1 (max 0 (2 * t - 1))

private theorem continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop

private theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t :=
  le_min zero_le_one (le_max_left _ _)

private theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := min_le_left _ _

private theorem cutoff_of_le {t : ℝ} (ht : t ≤ 1 / 2) : cutoff t = 0 := by
  unfold cutoff
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

private theorem cutoff_of_ge {t : ℝ} (ht : 1 ≤ t) : cutoff t = 1 := by
  unfold cutoff
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Weakly singular integrals over `∂Ω` are integrable and continuous in the parameter**: for
`F(x, ζ)` continuous on `{x ≠ ζ, ζ ∈ ∂Ω}` with `‖F(x, ζ)‖ ≤ C‖x − ζ‖^{−α}` for `0 < ‖x − ζ‖ ≤ 1`,
`ζ ∈ ∂Ω`, `0 ≤ α < m − 1`, `m ≥ 2`, every `F(x, ·)` is `σ`-integrable and
`x ↦ ∫_{∂Ω} F(x, ζ) dσ(ζ)` is continuous on `ℝᵐ`. -/
theorem integrable_and_continuous_integral_of_weaklySingular (hm : 2 ≤ m) {F : E → E → V}
    (hF : ContinuousOn (Function.uncurry F) {q | q.1 ≠ q.2 ∧ q.2 ∈ D.boundary})
    {C α : ℝ} (hα0 : 0 ≤ α) (hα : α < (m : ℝ) - 1)
    (hb : ∀ x, ∀ ζ ∈ D.boundary, x ≠ ζ → ‖x - ζ‖ ≤ 1 → ‖F x ζ‖ ≤ C * ‖x - ζ‖ ^ (-α)) :
    (∀ x, Integrable (F x) D.surfaceMeasure) ∧
      Continuous fun x => ∫ ζ, F x ζ ∂D.surfaceMeasure := by
  have hm0 : 0 < m := by omega
  set σ := D.surfaceMeasure
  have hSc := D.isCompact_boundary
  have hSm : MeasurableSet D.boundary := D.isClosed_boundary.measurableSet
  -- `σ`-a.e. `ζ` lies on `∂Ω` and differs from a given point
  have hae : ∀ x : E, ∀ᵐ ζ ∂σ, ζ ∈ D.boundary \ {x} := fun x => by
    filter_upwards [D.ae_mem_boundary,
      measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hm x)] with ζ h1 h2
    exact ⟨h1, h2⟩
  -- continuity of the sections
  have hsec : ∀ x : E, ContinuousOn (F x) (D.boundary \ {x}) := fun x =>
    hF.comp (f := fun ζ : E => (x, ζ)) (by fun_prop) fun ζ hζ => ⟨Ne.symm hζ.2, hζ.1⟩
  have hsec' : ∀ ζ ∈ D.boundary, ContinuousOn (fun x => F x ζ) {x | x ≠ ζ} := fun ζ hζ =>
    hF.comp (f := fun x : E => (x, ζ)) (by fun_prop) fun x hx => ⟨hx, hζ⟩
  have hmeas : ∀ x, AEStronglyMeasurable (F x) σ := fun x => by
    have h := (hsec x).aestronglyMeasurable (μ := σ) (hSm.diff (measurableSet_singleton x))
    rwa [Measure.restrict_eq_self_of_ae_mem (hae x)] at h
  -- bounds away from the diagonal
  have hfar : ∀ (x₀ : E) (δ : ℝ), 0 < δ → ∃ M, 0 ≤ M ∧ ∀ x ∈ closedBall x₀ 1, ∀ ζ ∈ D.boundary,
      δ ≤ ‖x - ζ‖ → ‖F x ζ‖ ≤ M := fun x₀ δ hδ => by
    have hK : IsCompact {q : E × E | q.1 ∈ closedBall x₀ 1 ∧ q.2 ∈ D.boundary ∧ δ ≤ ‖q.1 - q.2‖} :=
      ((isCompact_closedBall x₀ 1).prod hSc).of_isClosed_subset
        ((isClosed_closedBall.preimage continuous_fst).inter
          ((D.isClosed_boundary.preimage continuous_snd).inter
            (isClosed_le (continuous_const (y := δ)) (continuous_fst.sub continuous_snd).norm)))
        fun q hq => ⟨hq.1, hq.2.1⟩
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono fun q hq =>
      ⟨fun h => by have := hq.2.2; rw [h, sub_self, norm_zero] at this; linarith, hq.2.1⟩)
    exact ⟨max M 0, le_max_right _ _, fun x hx ζ hζ hxζ =>
      (hM (x, ζ) ⟨hx, hζ, hxζ⟩).trans (le_max_left _ _)⟩
  obtain ⟨A, -, hA⟩ := D.exists_integral_rpow_neg_le hm0 hα0 hα
  obtain ⟨C₁, hC₁, hball⟩ := D.exists_setIntegral_ball_rpow_neg_le hm0 hα0 hα
  -- integrability of the sections
  have hint : ∀ x, Integrable (F x) σ := fun x => by
    obtain ⟨M, hM0, hM⟩ := hfar x 1 one_pos
    refine Integrable.mono' (((hA x).1.const_mul |C|).add (integrable_const M)) (hmeas x) ?_
    filter_upwards [hae x] with ζ hζ
    have hne : x ≠ ζ := Ne.symm hζ.2
    have hr : 0 ≤ ‖ζ - x‖ ^ (-α) := by positivity
    show ‖F x ζ‖ ≤ |C| * ‖ζ - x‖ ^ (-α) + M
    by_cases h1 : ‖x - ζ‖ ≤ 1
    · have := hb x ζ hζ.1 hne h1
      rw [norm_sub_rev] at this
      calc ‖F x ζ‖ ≤ C * ‖ζ - x‖ ^ (-α) := this
        _ ≤ |C| * ‖ζ - x‖ ^ (-α) + M := by
          nlinarith [le_abs_self C]
    · have := hM x (mem_closedBall_self zero_le_one) ζ hζ.1 (le_of_not_ge h1)
      have : 0 ≤ |C| * ‖ζ - x‖ ^ (-α) := mul_nonneg (abs_nonneg C) hr
      linarith
  refine ⟨hint, continuous_iff_continuousAt.2 fun x₀ => ?_⟩
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  -- choose `δ ≤ 1` with `|C| C₁ δ^{m−1−α} < ε`
  have hexp : 0 < (m : ℝ) - 1 - α := by linarith
  have hlim : Tendsto (fun δ : ℝ => |C| * C₁ * δ ^ ((m : ℝ) - 1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Real.zero_rpow hexp.ne'] at h
    simpa using h.const_mul (|C| * C₁)
  obtain ⟨δ, hδε, hδ0, hδ1⟩ : ∃ δ, |C| * C₁ * δ ^ ((m : ℝ) - 1 - α) < ε ∧ 0 < δ ∧ δ < 1 := by
    obtain ⟨δ, h1, h2⟩ :=
      ((hlim.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨δ, h1, h2.1, h2.2⟩
  set G : E → E → V := fun x ζ => cutoff (‖x - ζ‖ / δ) • F x ζ with hGdef
  have hcut : ∀ x : E, Continuous fun ζ : E => cutoff (‖x - ζ‖ / δ) := fun x =>
    continuous_cutoff.comp (by fun_prop)
  have hGmeas : ∀ x, AEStronglyMeasurable (G x) σ := fun x =>
    (hcut x).aestronglyMeasurable.smul (hmeas x)
  have hGle : ∀ x ζ, ‖G x ζ‖ ≤ ‖F x ζ‖ := fun x ζ => by
    rw [hGdef, norm_smul, Real.norm_of_nonneg (cutoff_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _)
  have hGint : ∀ x, Integrable (G x) σ := fun x =>
    (hint x).norm.mono' (hGmeas x) (Eventually.of_forall fun ζ => hGle x ζ)
  obtain ⟨M, hM0, hM⟩ := hfar x₀ (δ / 2) (by positivity)
  refine ⟨ball x₀ 1, ball_mem_nhds x₀ one_pos, fun x => ∫ ζ, G x ζ ∂σ, ?_, fun x _ => hεu ?_⟩
  · refine continuousAt_of_dominated (bound := fun _ => M) (Eventually.of_forall hGmeas) ?_
      (integrable_const M) ?_
    · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
      filter_upwards [D.ae_mem_boundary] with ζ hζ
      by_cases h : δ / 2 ≤ ‖x - ζ‖
      · calc ‖G x ζ‖ = cutoff (‖x - ζ‖ / δ) * ‖F x ζ‖ := by
              rw [hGdef, norm_smul, Real.norm_of_nonneg (cutoff_nonneg _)]
          _ ≤ 1 * M := mul_le_mul (cutoff_le_one _) (hM x (ball_subset_closedBall hx) ζ hζ h)
              (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      · have h0 : cutoff (‖x - ζ‖ / δ) = 0 := cutoff_of_le (by
          rw [div_le_iff₀ hδ0]; linarith)
        simp only [hGdef, h0, zero_smul, norm_zero]
        exact hM0
    · filter_upwards [hae x₀] with ζ hζ
      have hc : ContinuousAt (fun x => F x ζ) x₀ :=
        (hsec' ζ hζ.1).continuousAt (isOpen_ne.mem_nhds (Ne.symm hζ.2))
      have hc' : ContinuousAt (fun x : E => cutoff (‖x - ζ‖ / δ)) x₀ :=
        (continuous_cutoff.comp (by fun_prop)).continuousAt
      exact hc'.smul hc
  · rw [dist_eq_norm, ← integral_sub (hint x) (hGint x)]
    have hbi : Integrable ((ball x δ).indicator fun ζ => |C| * ‖ζ - x‖ ^ (-α)) σ :=
      (IntegrableOn.integrable_indicator ((hball x δ hδ0).1.const_mul |C|) measurableSet_ball)
    have hle : ∀ᵐ ζ ∂σ, ‖F x ζ - G x ζ‖ ≤
        (ball x δ).indicator (fun ζ => |C| * ‖ζ - x‖ ^ (-α)) ζ := by
      filter_upwards [hae x] with ζ hζ
      have hne : x ≠ ζ := Ne.symm hζ.2
      have e : F x ζ - G x ζ = (1 - cutoff (‖x - ζ‖ / δ)) • F x ζ := by
        rw [hGdef, sub_smul, one_smul]
      by_cases h : δ ≤ ‖x - ζ‖
      · have h1 : cutoff (‖x - ζ‖ / δ) = 1 := cutoff_of_ge (by rw [le_div_iff₀ hδ0]; linarith)
        rw [e, h1, sub_self, zero_smul, norm_zero]
        exact indicator_nonneg (fun ζ _ => by positivity) ζ
      · have hmem : ζ ∈ ball x δ := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact lt_of_not_ge h
        rw [indicator_of_mem hmem, e, norm_smul,
          Real.norm_of_nonneg (by linarith [cutoff_le_one (‖x - ζ‖ / δ)])]
        have hb' := hb x ζ hζ.1 hne (by linarith)
        rw [norm_sub_rev] at hb'
        have hr : 0 ≤ ‖ζ - x‖ ^ (-α) := by positivity
        calc (1 - cutoff (‖x - ζ‖ / δ)) * ‖F x ζ‖ ≤ 1 * ‖F x ζ‖ :=
              mul_le_mul_of_nonneg_right (by linarith [cutoff_nonneg (‖x - ζ‖ / δ)])
                (norm_nonneg _)
          _ ≤ |C| * ‖ζ - x‖ ^ (-α) := by
              rw [one_mul]; exact hb'.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hr)
    calc ‖∫ ζ, (F x ζ - G x ζ) ∂σ‖
        ≤ ∫ ζ, (ball x δ).indicator (fun ζ => |C| * ‖ζ - x‖ ^ (-α)) ζ ∂σ :=
          norm_integral_le_of_norm_le hbi hle
      _ = |C| * ∫ ζ in ball x δ, ‖ζ - x‖ ^ (-α) ∂σ := by
          rw [integral_indicator measurableSet_ball, integral_const_mul]
      _ ≤ |C| * (C₁ * δ ^ ((m : ℝ) - 1 - α)) :=
          mul_le_mul_of_nonneg_left (hball x δ hδ0).2 (abs_nonneg C)
      _ < ε := by rw [← mul_assoc]; exact hδε

/-- `t ρ^{−(m−1)} ≤ t^α ρ^{−(m−2+α)}` for `0 < t ≤ ρ`, `α ≤ 1`. -/
private theorem mul_rpow_le_of_le {t ρ α : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) (hα1 : α ≤ 1) :
    t * ρ ^ (-((m : ℝ) - 1)) ≤ t ^ α * ρ ^ (-((m : ℝ) - 2 + α)) := by
  have hρ : 0 < ρ := ht.trans_le htρ
  have h1 : (t / ρ) ^ (1 : ℝ) ≤ (t / ρ) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (div_le_one_of_le₀ htρ hρ.le) hα1
  rw [Real.rpow_one, Real.div_rpow ht.le hρ.le] at h1
  have e₁ : ρ ^ (-((m : ℝ) - 1)) = ρ ^ (-((m : ℝ) - 2)) * ρ⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hρ]; ring_nf
  have e₂ : ρ ^ (-((m : ℝ) - 2 + α)) = ρ ^ (-((m : ℝ) - 2)) * (ρ ^ α)⁻¹ := by
    rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]; ring_nf
  rw [e₁, e₂]
  have hp : 0 ≤ ρ ^ (-((m : ℝ) - 2)) := by positivity
  calc t * (ρ ^ (-((m : ℝ) - 2)) * ρ⁻¹) = t / ρ * ρ ^ (-((m : ℝ) - 2)) := by ring
    _ ≤ t ^ α / ρ ^ α * ρ ^ (-((m : ℝ) - 2)) := mul_le_mul_of_nonneg_right h1 hp
    _ = _ := by ring

/-- **The Hölder gain of a weakly singular integral over `∂Ω`**, `m ≥ 2`, `0 < α < 1`: for a kernel
with `‖F(x, ζ)‖ ≤ A‖x − ζ‖^{2−m}` and the Lipschitz bound
`‖F(x, ζ) − F(x', ζ)‖ ≤ A‖x − x'‖‖x − ζ‖^{1−m}` for `2‖x − x'‖ ≤ ‖x − ζ‖`, on `∂Ω`,
`x ↦ ∫_{∂Ω} F(x, ζ) dσ(ζ)` is bounded by `KA` and `α`-Hölder on `∂Ω` with constant `KA`, `K`
depending only on `Ω` and `α`: near `x` (`‖ζ − x‖ < 2t`, `t = ‖x − x'‖`) both integrals are
`O(At)`, far from it `t‖x − ζ‖^{1−m} ≤ t^α‖x − ζ‖^{2−m−α}`, integrable since `α < 1`. -/
theorem exists_holder_integral_of_weaklySingular (hm : 2 ≤ m) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) : ∃ K, 0 ≤ K ∧ ∀ (F : E → E → V) (A : ℝ), 0 ≤ A →
      (∀ x, Integrable (F x) D.surfaceMeasure) →
      (∀ x ∈ D.boundary, ∀ ζ ∈ D.boundary, x ≠ ζ →
        ‖F x ζ‖ ≤ A * ‖x - ζ‖ ^ (-((m : ℝ) - 2))) →
      (∀ x ∈ D.boundary, ∀ x' ∈ D.boundary, ∀ ζ ∈ D.boundary, x ≠ ζ → x' ≠ ζ →
        2 * ‖x - x'‖ ≤ ‖x - ζ‖ →
        ‖F x ζ - F x' ζ‖ ≤ A * ‖x - x'‖ * ‖x - ζ‖ ^ (-((m : ℝ) - 1))) →
      ∀ x ∈ D.boundary, ∀ x' ∈ D.boundary,
        ‖∫ ζ, F x ζ ∂D.surfaceMeasure‖ ≤ K * A ∧
        ‖∫ ζ, F x ζ ∂D.surfaceMeasure - ∫ ζ, F x' ζ ∂D.surfaceMeasure‖ ≤
          K * A * ‖x - x'‖ ^ α := by
  have hm0 : 0 < m := by omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set σ := D.surfaceMeasure
  obtain ⟨C₁, hC₁0, hC₁⟩ := D.exists_setIntegral_ball_rpow_neg_le hm0 (α := (m : ℝ) - 2)
    (by linarith) (by linarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ := D.exists_integral_rpow_neg_le hm0 (α := (m : ℝ) - 2)
    (by linarith) (by linarith)
  obtain ⟨C₃, hC₃0, hC₃⟩ := D.exists_integral_rpow_neg_le hm0 (α := (m : ℝ) - 2 + α)
    (by linarith) (by linarith)
  refine ⟨2 * C₂ + 5 * C₁ + C₃, by positivity, fun F A hA hint hb hL x hx x' hx' => ?_⟩
  have hae : ∀ y : E, ∀ᵐ ζ ∂σ, ζ ∈ D.boundary ∧ ζ ≠ y := fun y => by
    filter_upwards [D.ae_mem_boundary,
      measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hm y)] with ζ h1 h2
    exact ⟨h1, h2⟩
  -- the pointwise bound, a.e.
  have hpt : ∀ y ∈ D.boundary, ∀ᵐ ζ ∂σ, ‖F y ζ‖ ≤ A * ‖ζ - y‖ ^ (-((m : ℝ) - 2)) := fun y hy => by
    filter_upwards [hae y] with ζ ⟨h1, h2⟩
    rw [norm_sub_rev]; exact hb y hy ζ h1 (Ne.symm h2)
  -- the sup bound
  have hsup : ∀ y ∈ D.boundary, ‖∫ ζ, F y ζ ∂σ‖ ≤ C₂ * A := fun y hy => by
    obtain ⟨hi, hle⟩ := hC₂ y
    refine (norm_integral_le_of_norm_le (hi.const_mul A) (hpt y hy)).trans ?_
    rw [integral_const_mul]
    nlinarith
  refine ⟨(hsup x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hA), ?_⟩
  set t := ‖x - x'‖ with ht
  rcases eq_or_lt_of_le (norm_nonneg (x - x')) with ht0 | ht0
  · rw [← ht] at ht0
    have : x = x' := sub_eq_zero.1 (norm_eq_zero.1 ht0.symm)
    subst this
    simp only [sub_self, norm_zero]
    positivity
  rw [← ht] at ht0
  have hKA : 0 ≤ (2 * C₂ + 5 * C₁ + C₃) * A := by positivity
  rcases le_or_gt 1 t with ht1 | ht1
  · -- far apart: the sup bound twice
    have h1 : 1 ≤ t ^ α := Real.one_le_rpow ht1 hα0.le
    calc ‖∫ ζ, F x ζ ∂σ - ∫ ζ, F x' ζ ∂σ‖ ≤ C₂ * A + C₂ * A :=
          (norm_sub_le _ _).trans (add_le_add (hsup x hx) (hsup x' hx'))
      _ ≤ (2 * C₂ + 5 * C₁ + C₃) * A := by nlinarith
      _ ≤ (2 * C₂ + 5 * C₁ + C₃) * A * t ^ α := le_mul_of_one_le_right hKA h1
  -- `0 < t < 1`: split at `ball x (2t)`
  set N := ball x (2 * t)
  have hN : MeasurableSet N := measurableSet_ball
  have htα : t ≤ t ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hα1.le
  rw [← integral_add_compl hN (hint x), ← integral_add_compl hN (hint x'),
    show ∀ a b c d : V, a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by abel,
    ← integral_sub ((hint x).integrableOn : IntegrableOn (F x) Nᶜ σ)
      ((hint x').integrableOn : IntegrableOn (F x') Nᶜ σ)]
  -- near part
  have near₁ : ‖∫ ζ in N, F x ζ ∂σ‖ ≤ A * (C₁ * (2 * t)) := by
    obtain ⟨hi, hle⟩ := hC₁ x (2 * t) (by positivity)
    refine (norm_integral_le_of_norm_le (hi.const_mul A) (ae_restrict_of_ae (hpt x hx))).trans ?_
    rw [integral_const_mul]
    have := hle; simp only [show (m : ℝ) - 1 - ((m : ℝ) - 2) = 1 by ring, Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_left this hA
  have near₂ : ‖∫ ζ in N, F x' ζ ∂σ‖ ≤ A * (C₁ * (3 * t)) := by
    obtain ⟨hi, hle⟩ := hC₁ x' (3 * t) (by positivity)
    have hsub : N ⊆ ball x' (3 * t) := fun ζ hζ => by
      rw [mem_ball, dist_eq_norm] at hζ ⊢
      have := norm_sub_le_norm_sub_add_norm_sub ζ x x'
      rw [← ht] at this
      linarith
    have hmono : ∫ ζ in N, ‖ζ - x'‖ ^ (-((m : ℝ) - 2)) ∂σ ≤
        ∫ ζ in ball x' (3 * t), ‖ζ - x'‖ ^ (-((m : ℝ) - 2)) ∂σ :=
      setIntegral_mono_set hi (Eventually.of_forall fun ζ => by positivity)
        (Eventually.of_forall hsub)
    refine (norm_integral_le_of_norm_le ((hi.mono_set hsub).const_mul A)
      (ae_restrict_of_ae (hpt x' hx'))).trans ?_
    rw [integral_const_mul]
    have := hle; simp only [show (m : ℝ) - 1 - ((m : ℝ) - 2) = 1 by ring, Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_left (hmono.trans this) hA
  -- far part
  have far : ‖∫ ζ in Nᶜ, (F x ζ - F x' ζ) ∂σ‖ ≤ A * t ^ α * C₃ := by
    obtain ⟨hi, hle⟩ := hC₃ x
    have hpt' : ∀ᵐ ζ ∂σ.restrict Nᶜ, ‖F x ζ - F x' ζ‖ ≤
        A * t ^ α * ‖ζ - x‖ ^ (-((m : ℝ) - 2 + α)) := by
      refine (ae_restrict_iff' hN.compl).2 ?_
      filter_upwards [hae x, hae x'] with ζ h12 h3' hζN
      obtain ⟨h1, h2⟩ := h12
      have h3 := h3'.2
      have hfar : 2 * t ≤ ‖x - ζ‖ := by
        simpa [N, mem_ball, dist_eq_norm, norm_sub_rev] using hζN
      have hl := hL x hx x' hx' ζ h1 (Ne.symm h2) (Ne.symm h3) hfar
      rw [norm_sub_rev ζ x]
      refine hl.trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_rpow_le_of_le ht0 (by linarith) hα1.le) hA
    refine (norm_integral_le_of_norm_le (hi.const_mul _).integrableOn hpt').trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi
      (Eventually.of_forall fun ζ => by positivity)).trans hle) (by positivity)
  calc ‖(∫ ζ in N, F x ζ ∂σ - ∫ ζ in N, F x' ζ ∂σ) + ∫ ζ in Nᶜ, (F x ζ - F x' ζ) ∂σ‖
      ≤ A * (C₁ * (2 * t)) + A * (C₁ * (3 * t)) + A * t ^ α * C₃ :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add near₁ near₂))
          far)
    _ ≤ (2 * C₂ + 5 * C₁ + C₃) * A * t ^ α := by
        have h5 : A * C₁ * t ≤ A * C₁ * t ^ α := mul_le_mul_of_nonneg_left htα (by positivity)
        have : 0 ≤ C₂ * A * t ^ α := by positivity
        nlinarith

end SmoothDomain

end ClassicalAnalysis
