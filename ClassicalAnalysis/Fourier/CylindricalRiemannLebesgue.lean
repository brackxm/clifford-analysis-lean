/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Riemann–Lebesgue lemmas for radial and cylindrical phases

Clifford-free.  For an integrable `h`, the oscillatory integrals whose phase is the distance to a
point or to a line tend to `0`:

* `tendsto_integral_cexp_mul_norm_smul` — on `ℝⁿ`, `n ≥ 1`:
  `∫ e^{iρ|y|} h(y) dy → 0` as `|ρ| → ∞`.  In polar coordinates (mathlib's
  `Measure.measurePreserving_homeomorphUnitSphereProd`) the integral is
  `∫_{S^{n−1}} ∫₀^∞ e^{iρr} h(rω) r^{n−1} dr dσ(ω)`; the inner integral tends to `0` for almost
  every
  `ω` by the one-dimensional Riemann–Lebesgue lemma, and dominated convergence on the sphere ends
  the proof.
* `tendsto_integral_cexp_mul_dist_axis_smul` — on `ℝⁿ⁺¹`, the phase `√(|x|² − x_{n+1}²)`, the
  distance to the last axis: Fubini along the axis and the radial lemma on `ℝⁿ`.
* `tendsto_integral_cexp_mul_dist_line_smul` — on `ℝᵐ`, `m ≥ 2`, and `η` a unit vector, the phase
  `√(|x|²|η|² − ⟨x, η⟩²)`, the distance to the line `ℝη`: a reflection carries `η` to the last
  basis vector.  `tendsto_integral_cos_sin_mul_dist_line_smul`
  — the cosine and sine forms.
* `tendsto_integral_norm_comp_sub` — for linear isometries `Qₖ → Q` pointwise,
  `∫ |h(Qₖx) − h(Qx)| dx → 0`: the continuity of the action of the orthogonal group on `L¹`, by
  density of the continuous functions with compact support.

These are the steps of the Riemann–Lebesgue lemma of the cylindrical Fourier transform
[BDeSS10b, Theorem 2].  See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `cocompact` of a proper normed group is countably generated. -/
instance isCountablyGenerated_cocompact_of_proper {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] : (cocompact E).IsCountablyGenerated := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  infer_instance

/-! ## The radial phase -/

section Radial

variable {n : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin n)

/-- Polar coordinates on `ℝⁿ` for an arbitrary integrand: `∫ g = ∫_{S^{n−1} × (0, ∞)} g(rω)`. -/
theorem integral_eq_integral_sphere_prod (hn : 0 < n) (g : F → V) :
    ∫ y, g y = ∫ p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ), g (p.2.1 • (p.1 : F))
      ∂(volume : Measure F).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ := (volume : Measure F)
  have h := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)
    (fun p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ) => g (p.2.1 • (p.1 : F)))
  rw [← h]
  have h0 : ∫ y, g y ∂μ = ∫ y in ({0}ᶜ : Set F), g y ∂μ := by
    rw [restrict_compl_singleton]
  rw [h0, ← integral_subtype_comap (measurableSet_singleton _).compl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
    smul_inv_smul₀ (norm_ne_zero_iff.2 x.2)]

omit [NormedSpace ℂ V] in
/-- Integrability in polar coordinates. -/
theorem integrable_iff_integrable_sphere_prod (hn : 0 < n) {g : F → V} :
    Integrable g ↔ Integrable (fun p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ) =>
      g (p.2.1 • (p.1 : F)))
      ((volume : Measure F).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ := (volume : Measure F)
  have h := μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)
    (g := fun p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ) => g (p.2.1 • (p.1 : F)))
  rw [← h]
  have h0 : Integrable g μ ↔ IntegrableOn g ({0}ᶜ : Set F) μ := by
    rw [IntegrableOn, restrict_compl_singleton]
  rw [h0, integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
    homeomorphUnitSphereProd_apply_fst_coe, smul_inv_smul₀ (norm_ne_zero_iff.2 x.2)]

/-- The integral against `r^k dr` on `(0, ∞)` as an integral over `ℝ`. -/
theorem integral_volumeIoiPow_eq_integral_indicator (k : ℕ) (g : ℝ → V) :
    ∫ r : Ioi (0 : ℝ), g r ∂Measure.volumeIoiPow k =
      ∫ r, (Ioi (0 : ℝ)).indicator (fun r => r ^ k • g r) r := by
  rw [integral_indicator measurableSet_Ioi]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ k) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- **The one-dimensional Riemann–Lebesgue lemma** in the form `∫ e^{iρr} G(r) dr → 0`. -/
theorem tendsto_integral_cexp_mul_smul (G : ℝ → V) :
    Tendsto (fun ρ : ℝ => ∫ r, Complex.exp (((ρ * r : ℝ) : ℂ) * Complex.I) • G r)
      (cocompact ℝ) (𝓝 0) := by
  have h := tendsto_integral_exp_inner_smul_cocompact (V := ℝ) G
  have hc : (-(2 * π)⁻¹ : ℝ) ≠ 0 := by
    have := Real.pi_pos; exact neg_ne_zero.2 (inv_ne_zero (by positivity))
  have hm : Tendsto (fun ρ : ℝ => -(2 * π)⁻¹ * ρ) (cocompact ℝ) (cocompact ℝ) := by
    have := (Homeomorph.mulLeft₀ _ hc).map_cocompact
    exact this.le
  refine (h.comp hm).congr fun ρ => ?_
  simp only [Function.comp_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  have := Real.pi_pos
  push_cast
  field_simp

/-- **The radial Riemann–Lebesgue lemma**: on `ℝⁿ`, `n ≥ 1`, `∫ e^{iρ|y|} h(y) dy → 0` as
`|ρ| → ∞`, for integrable `h`. -/
theorem tendsto_integral_cexp_mul_norm_smul (hn : 0 < n) {h : F → V}
    (hh : Integrable h) :
    Tendsto (fun ρ : ℝ => ∫ y, Complex.exp (((ρ * ‖y‖ : ℝ) : ℂ) * Complex.I) • h y)
      (cocompact ℝ) (𝓝 0) := by
  set k := Module.finrank ℝ F - 1
  set σ := (volume : Measure F).toSphere
  have hH : Integrable (fun p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ) => h (p.2.1 • (p.1 : F)))
      (σ.prod (Measure.volumeIoiPow k)) :=
    (integrable_iff_integrable_sphere_prod hn).1 hh
  have hnorm : ∀ p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ), ‖p.2.1 • (p.1 : F)‖ = p.2.1 :=
    fun p => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2, norm_eq_of_mem_sphere p.1, mul_one]
  have hint : ∀ ρ : ℝ, Integrable (fun p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ) =>
      Complex.exp (((ρ * p.2.1 : ℝ) : ℂ) * Complex.I) • h (p.2.1 • (p.1 : F)))
      (σ.prod (Measure.volumeIoiPow k)) := fun ρ =>
    hH.bdd_smul (φ := fun p : Metric.sphere (0 : F) 1 × Ioi (0 : ℝ) =>
      Complex.exp (((ρ * p.2.1 : ℝ) : ℂ) * Complex.I)) 1
      (by fun_prop)
      (Eventually.of_forall fun p => by rw [Complex.norm_exp_ofReal_mul_I])
  have hrw : ∀ ρ : ℝ, ∫ y, Complex.exp (((ρ * ‖y‖ : ℝ) : ℂ) * Complex.I) • h y =
      ∫ ω, (∫ r, Complex.exp (((ρ * r.1 : ℝ) : ℂ) * Complex.I) • h (r.1 • (ω : F))
        ∂Measure.volumeIoiPow k) ∂σ := fun ρ => by
    rw [integral_eq_integral_sphere_prod hn]
    simp_rw [hnorm]
    exact integral_prod _ (hint ρ)
  simp_rw [hrw]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := σ) (l := cocompact ℝ)
    (f := fun _ => (0 : V))
    (fun ω => ∫ r, ‖h (r.1 • (ω : F))‖ ∂Measure.volumeIoiPow k)
    (Eventually.of_forall fun ρ => (hint ρ).integral_prod_left.aestronglyMeasurable)
    (Eventually.of_forall fun ρ => Eventually.of_forall fun ω => by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1
      funext r
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    hH.integral_norm_prod_left
    (Eventually.of_forall fun ω => by
      have h1 := tendsto_integral_cexp_mul_smul
        ((Ioi (0 : ℝ)).indicator (fun r => r ^ k • h (r • (ω : F))))
      refine h1.congr fun ρ => ?_
      rw [integral_volumeIoiPow_eq_integral_indicator k
        (fun r => Complex.exp (((ρ * r : ℝ) : ℂ) * Complex.I) • h (r • (ω : F)))]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [indicator]
      split_ifs
      · rw [smul_comm]
      · rw [smul_zero])
  simpa using hlim

end Radial


/-! ## The distance to an axis -/

section Axis

variable {n : ℕ}

/-- The splitting `ℝⁿ⁺¹ ≅ ℝ × ℝⁿ` along the last coordinate, `(t, y) ↦ (y, t)`. -/
def axisSplitEquiv (n : ℕ) : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

theorem measurePreserving_axisSplitEquiv :
    MeasurePreserving (axisSplitEquiv n) (volume.prod volume) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ))
      (Fin.last n)).symm

theorem axisSplitEquiv_last (p : ℝ × (Fin n → ℝ)) : axisSplitEquiv n p (Fin.last n) = p.1 := by
  simp [axisSplitEquiv, MeasurableEquiv.piFinSuccAbove]

theorem axisSplitEquiv_castSucc (p : ℝ × (Fin n → ℝ)) (i : Fin n) :
    axisSplitEquiv n p (Fin.castSucc i) = p.2 i := by
  simp [axisSplitEquiv, MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]

/-- The distance of `(y, t)` to the last axis is `|y|`. -/
theorem sqrt_norm_sq_sub_last_axisSplitEquiv (p : ℝ × (Fin n → ℝ)) :
    √(‖axisSplitEquiv n p‖ ^ 2 - axisSplitEquiv n p (Fin.last n) ^ 2) =
      ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq (WithLp.toLp 2 p.2)]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [axisSplitEquiv_castSucc, axisSplitEquiv_last, Real.norm_eq_abs, sq_abs]
  ring

/-- **The axial Riemann–Lebesgue lemma**: on `ℝⁿ⁺¹`, `n ≥ 1`,
`∫ e^{iρ√(|x|² − x_{n+1}²)} h(x) dx → 0` as `|ρ| → ∞`. -/
theorem tendsto_integral_cexp_mul_dist_axis_smul (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → V} (hh : Integrable h) :
    Tendsto (fun ρ : ℝ => ∫ x, Complex.exp (((ρ * √(‖x‖ ^ 2 - x (Fin.last n) ^ 2) : ℝ) : ℂ) *
      Complex.I) • h x) (cocompact ℝ) (𝓝 0) := by
  have hΦ := measurePreserving_axisSplitEquiv (n := n)
  have hH : Integrable (fun p => h (axisSplitEquiv n p)) (volume.prod volume) :=
    (hΦ.integrable_comp_emb (axisSplitEquiv n).measurableEmbedding).2 hh
  have hint : ∀ ρ : ℝ, Integrable (fun p : ℝ × (Fin n → ℝ) =>
      Complex.exp (((ρ * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin n))‖ : ℝ) : ℂ) *
        Complex.I) • h (axisSplitEquiv n p)) (volume.prod volume) := fun ρ =>
    hH.bdd_smul (φ := fun p : ℝ × (Fin n → ℝ) =>
      Complex.exp (((ρ * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin n))‖ : ℝ) : ℂ) *
        Complex.I)) 1 (by fun_prop)
      (Eventually.of_forall fun p => by rw [Complex.norm_exp_ofReal_mul_I])
  have hrw : ∀ ρ : ℝ, ∫ x, Complex.exp (((ρ * √(‖x‖ ^ 2 - x (Fin.last n) ^ 2) : ℝ) : ℂ) *
      Complex.I) • h x = ∫ t, ∫ z : EuclideanSpace ℝ (Fin n),
        Complex.exp (((ρ * ‖z‖ : ℝ) : ℂ) * Complex.I) • h (axisSplitEquiv n (t, WithLp.ofLp z))
      := fun ρ => by
    rw [← hΦ.integral_comp' (fun x => Complex.exp (((ρ * √(‖x‖ ^ 2 - x (Fin.last n) ^ 2) : ℝ) :
      ℂ) * Complex.I) • h x)]
    simp_rw [sqrt_norm_sq_sub_last_axisSplitEquiv]
    rw [integral_prod _ (hint ρ)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
      (fun y : Fin n → ℝ =>
        Complex.exp (((ρ * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ : ℝ) : ℂ) *
          Complex.I) • h (axisSplitEquiv n (t, y)))).symm
  simp_rw [hrw]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
    (l := cocompact ℝ) (f := fun _ => (0 : V))
    (F := fun ρ t => ∫ z : EuclideanSpace ℝ (Fin n),
        Complex.exp (((ρ * ‖z‖ : ℝ) : ℂ) * Complex.I) • h (axisSplitEquiv n (t, WithLp.ofLp z)))
    (fun t => ∫ y, ‖h (axisSplitEquiv n (t, y))‖)
    (Eventually.of_forall fun ρ => by
      have := (hint ρ).integral_prod_left.aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun t => ?_)
      exact (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
        (fun y : Fin n → ℝ =>
          Complex.exp (((ρ * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ : ℝ) : ℂ) *
            Complex.I) • h (axisSplitEquiv n (t, y))))).symm)
    (Eventually.of_forall fun ρ => Eventually.of_forall fun t => by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
        (fun y : Fin n → ℝ =>
          ‖h (axisSplitEquiv n (t, y))‖)]
      congr 1
      funext z
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rfl)
    hH.integral_norm_prod_left
    (by
      filter_upwards [hH.prod_right_ae] with t ht
      refine tendsto_integral_cexp_mul_norm_smul hn ?_
      have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
      exact (hv.integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding).2 ht)
  simpa using hlim

end Axis

/-! ## The distance to a line -/

section Line

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The cylindrical Riemann–Lebesgue lemma**: on `ℝᵐ`, `m ≥ 2`, for a unit vector `η`,
`∫ e^{iρ√(|x|²|η|² − ⟨x, η⟩²)} h(x) dx → 0` as `|ρ| → ∞`. -/
theorem tendsto_integral_cexp_mul_dist_line_smul (hm : 2 ≤ m) {η : E}
    (hη : ‖η‖ = 1) {h : E → V} (hh : Integrable h) :
    Tendsto (fun ρ : ℝ => ∫ x, Complex.exp (((ρ * √(‖x‖ ^ 2 * ‖η‖ ^ 2 - ⟪x, η⟫ ^ 2) : ℝ) : ℂ) *
      Complex.I) • h x) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1 with he
  have hne : ‖e‖ = 1 := by simp [he]
  set R := Submodule.reflection (ℝ ∙ (η - e))ᗮ with hRdef
  have hR : R η = e := Submodule.reflection_sub (by rw [hη, hne])
  have hRe : R e = η := by rw [← hR, Submodule.reflection_reflection]
  have hmp := R.measurePreserving
  have hphase : ∀ y, √(‖R y‖ ^ 2 * ‖η‖ ^ 2 - ⟪R y, η⟫ ^ 2) = √(‖y‖ ^ 2 - y (Fin.last n) ^ 2) :=
    fun y => by
      rw [LinearIsometryEquiv.norm_map, hη, ← hRe, LinearIsometryEquiv.inner_map_map, he,
        EuclideanSpace.inner_single_right]
      simp
  have h1 := tendsto_integral_cexp_mul_dist_axis_smul (by omega : 0 < n)
    ((hmp.integrable_comp_emb R.toHomeomorph.measurableEmbedding).2 hh)
  refine h1.congr fun ρ => ?_
  rw [← hmp.integral_comp R.toHomeomorph.measurableEmbedding (fun x =>
    Complex.exp (((ρ * √(‖x‖ ^ 2 * ‖η‖ ^ 2 - ⟪x, η⟫ ^ 2) : ℝ) : ℂ) * Complex.I) • h x)]
  simp only [Function.comp_apply, hphase]

/-- From `∫ e^{iρd} h → 0` to the cosine and sine forms. -/
theorem tendsto_integral_cos_sin_of_tendsto_cexp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : α → ℝ} (hd : AEStronglyMeasurable d μ) {h : α → V} (hh : Integrable h μ)
    (H : Tendsto (fun ρ : ℝ => ∫ x, Complex.exp (((ρ * d x : ℝ) : ℂ) * Complex.I) • h x ∂μ)
      (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun ρ : ℝ => ∫ x, ((Real.cos (ρ * d x) : ℝ) : ℂ) • h x ∂μ) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun ρ : ℝ => ∫ x, ((Real.sin (ρ * d x) : ℝ) : ℂ) • h x ∂μ) (cocompact ℝ)
        (𝓝 0) := by
  have Hn : Tendsto (fun ρ : ℝ => ∫ x, Complex.exp ((((-ρ) * d x : ℝ) : ℂ) * Complex.I) • h x ∂μ)
      (cocompact ℝ) (𝓝 0) := H.comp (Homeomorph.neg ℝ).map_cocompact.le
  have hint : ∀ ρ : ℝ, Integrable (fun x => Complex.exp (((ρ * d x : ℝ) : ℂ) * Complex.I) • h x)
      μ := fun ρ => hh.bdd_smul (φ := fun x => Complex.exp (((ρ * d x : ℝ) : ℂ) * Complex.I)) 1
    (by
      have : AEStronglyMeasurable (fun x => ((ρ * d x : ℝ) : ℂ) * Complex.I) μ :=
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hd.const_mul ρ)).mul
          aestronglyMeasurable_const)
      exact Complex.continuous_exp.comp_aestronglyMeasurable this)
    (Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  constructor
  · have h2 := (H.add Hn).const_smul (2⁻¹ : ℂ)
    simp only [add_zero, smul_zero] at h2
    refine h2.congr fun ρ => ?_
    rw [← integral_add (hint ρ) (hint (-ρ)), ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← add_smul, smul_smul, Complex.ofReal_cos, Complex.cos]
    congr 1
    push_cast
    ring_nf
  · have h2 := (Hn.sub H).const_smul (Complex.I / 2)
    simp only [sub_zero, smul_zero] at h2
    refine h2.congr fun ρ => ?_
    rw [← integral_sub (hint (-ρ)) (hint ρ), ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← sub_smul, smul_smul, Complex.ofReal_sin, Complex.sin]
    congr 1
    push_cast
    ring_nf

/-- **The cylindrical Riemann–Lebesgue lemma, cosine and sine forms**. -/
theorem tendsto_integral_cos_sin_mul_dist_line_smul (hm : 2 ≤ m) {η : E}
    (hη : ‖η‖ = 1) {h : E → V} (hh : Integrable h) :
    Tendsto (fun ρ : ℝ => ∫ x, ((Real.cos (ρ * √(‖x‖ ^ 2 * ‖η‖ ^ 2 - ⟪x, η⟫ ^ 2)) : ℝ) : ℂ) • h x)
        (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun ρ : ℝ => ∫ x, ((Real.sin (ρ * √(‖x‖ ^ 2 * ‖η‖ ^ 2 - ⟪x, η⟫ ^ 2)) : ℝ) : ℂ) •
        h x) (cocompact ℝ) (𝓝 0) :=
  tendsto_integral_cos_sin_of_tendsto_cexp (by fun_prop) hh
    (tendsto_integral_cexp_mul_dist_line_smul hm hη hh)

/-! ## The orthogonal group acts continuously on `L¹` -/

/-- **`∫ |h(Qₖx) − h(Q x)| dx → 0`** for linear isometries `Qₖ → Q` pointwise. -/
theorem tendsto_integral_norm_comp_sub {Q : ℕ → E ≃ₗᵢ[ℝ] E} {Q₀ : E ≃ₗᵢ[ℝ] E}
    (hQ : ∀ x, Tendsto (fun k => Q k x) atTop (𝓝 (Q₀ x))) {h : E → V} (hh : Integrable h) :
    Tendsto (fun k => ∫ x, ‖h (Q k x) - h (Q₀ x)‖) atTop (𝓝 0) := by
  have hcomp : ∀ (P : E ≃ₗᵢ[ℝ] E) (g : E → V),
      ∫ x, ‖g (P x)‖ = ∫ x, ‖g x‖ := fun P g =>
    P.measurePreserving.integral_comp P.toHomeomorph.measurableEmbedding (fun x => ‖g x‖)
  have hicomp : ∀ (P : E ≃ₗᵢ[ℝ] E) {g : E → V}, Integrable g → Integrable (fun x => g (P x)) :=
    fun P g hg => (P.measurePreserving.integrable_comp_emb P.toHomeomorph.measurableEmbedding).2 hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgc, hgε, hgcont, hgint⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨C, hC⟩ := hgcont.bounded_above_of_compact_support hgc
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ y, R < ‖y‖ → g y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hy' => by
      have := hR hy'
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  have hbound : ∀ (P : E ≃ₗᵢ[ℝ] E) x, ‖g (P x)‖ ≤ (Metric.closedBall (0 : E) R).indicator
      (fun _ => C) x := fun P x => by
    by_cases hx : ‖x‖ ≤ R
    · rw [indicator_of_mem (by simpa using hx)]; exact hC _
    · rw [indicator_of_notMem (by simpa using hx), hzero (P x) (by rw [P.norm_map]; linarith),
        norm_zero]
  have hbint : Integrable ((Metric.closedBall (0 : E) R).indicator (fun _ => C)) := by
    refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hA : Tendsto (fun k => ∫ x, ‖g (Q k x) - g (Q₀ x)‖) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence
      (fun x => 2 * (Metric.closedBall (0 : E) R).indicator (fun _ => C) x)
      (F := fun k x => ‖g (Q k x) - g (Q₀ x)‖) (f := fun _ => 0)
      (fun k => ((hgcont.comp (Q k).continuous).sub
        (hgcont.comp Q₀.continuous)).norm.aestronglyMeasurable)
      (hbint.const_mul 2)
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        refine (norm_sub_le _ _).trans ?_
        linarith [hbound (Q k) x, hbound Q₀ x])
      (Eventually.of_forall fun x => by
        have := ((hgcont.tendsto _).comp (hQ x)).sub_const (g (Q₀ x))
        simpa using this.norm)
    simpa using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hA (ε / 4) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have hNk := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hNk ⊢
  have i1 : Integrable (fun x => ‖h (Q k x) - g (Q k x)‖) :=
    ((hicomp (Q k) hh).sub (hicomp (Q k) hgint)).norm
  have i2 : Integrable (fun x => ‖g (Q k x) - g (Q₀ x)‖) :=
    ((hicomp (Q k) hgint).sub (hicomp Q₀ hgint)).norm
  have i3 : Integrable (fun x => ‖g (Q₀ x) - h (Q₀ x)‖) :=
    ((hicomp Q₀ hgint).sub (hicomp Q₀ hh)).norm
  have hle : ∫ x, ‖h (Q k x) - h (Q₀ x)‖ ≤
      (∫ x, ‖h (Q k x) - g (Q k x)‖) + (∫ x, ‖g (Q k x) - g (Q₀ x)‖) +
        ∫ x, ‖g (Q₀ x) - h (Q₀ x)‖ := by
    calc ∫ x, ‖h (Q k x) - h (Q₀ x)‖ ≤ ∫ x, (‖h (Q k x) - g (Q k x)‖ +
          ‖g (Q k x) - g (Q₀ x)‖ + ‖g (Q₀ x) - h (Q₀ x)‖) := by
          refine integral_mono (((hicomp (Q k) hh).sub (hicomp Q₀ hh)).norm) ((i1.add i2).add i3)
            fun x => ?_
          calc ‖h (Q k x) - h (Q₀ x)‖ = ‖(h (Q k x) - g (Q k x)) + (g (Q k x) - g (Q₀ x)) +
                (g (Q₀ x) - h (Q₀ x))‖ := by congr 1; abel
            _ ≤ _ := norm_add₃_le
      _ = _ := by
          have i12 : Integrable (fun x => ‖h (Q k x) - g (Q k x)‖ + ‖g (Q k x) - g (Q₀ x)‖) :=
            i1.add i2
          rw [integral_add i12 i3, integral_add i1 i2]
  have e1 : ∫ x, ‖h (Q k x) - g (Q k x)‖ ≤ ε / 4 := by
    rw [hcomp (Q k) (fun y => h y - g y)]; exact hgε
  have e3 : ∫ x, ‖g (Q₀ x) - h (Q₀ x)‖ ≤ ε / 4 := by
    rw [hcomp Q₀ (fun y => g y - h y)]
    simpa only [norm_sub_rev] using hgε
  linarith

end Line

end ClassicalAnalysis
