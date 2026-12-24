/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordFourierClassKernel
public import CliffordAnalysis.Transform.EvenCliffordFourierSchwartz
public import ClassicalAnalysis.DistributionTheory.TemperateKernelDecay

/-!
# Integral transforms with Clifford kernels: §6 of [DBDS11] for abstract kernels

[DBDS11, §6].  For kernels `K : E × E → ℂ_m` on `E = ℝᵐ` and the integral transform
`T_K f(y) = (2π)^{−m/2} ∫ K(x, y) f(x) dV(x)` (`cfClassTransform` of
`Transform/CliffordFourierClassKernel.lean`), the analysis of [DBDS11, §6] under hypotheses on `K`
alone, to be instantiated by the kernels `K^i_{±,m}`:

* `integrable_cfClassTransform_of_bound`, `continuous_cfClassTransform_of_bound` — **Theorem 6.2**:
  a continuous kernel with `‖K(x, y)‖ ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ` defines `T_K f` for every
  `f ∈ B_i(ℝᵐ) ⊗ ℂ_m` (`f ∈ L¹`, `∫ (1 + |x|)ⁱ |f| < ∞`), and `T_K f` is continuous.
* `cfClassTransformC` — `T_K` on `𝓢(ℝᵐ; ℂ_m)`, into the smooth functions, for `K` of temperate
  growth; `dirac_cfClassTransformC`, `cfClassTransformC_dirac` — **Proposition 6.5**: the left
  Dirac system `∑ⱼ eⱼ ∂_{yⱼ} K₊ = c K₋ x` gives `∂_y T_{K₊}[f] = c T_{K₋}[x f]`, the right one
  `∑ⱼ ∂_{xⱼ} K₊ eⱼ = d y K₋` gives `T_{K₊}[∂ₓ f] = −d y T_{K₋}[f]` (integration by parts);
  `cfClassTransform_dirac_dirac` — with the right system of `K₋` (constant `d'`),
  `T_{K₊}[∂² f] = −d d' |y|² T_{K₊}[f]`, i.e. `T_{K₊}[Δf] = d d' |y|² T_{K₊}[f]`.
* `cfClassTransformSchwartz` — **Theorem 6.3, first claim**: a kernel of temperate growth with
  `|y|² T_K f = T_K (L f)` for a continuous `L` on `𝓢` gives a continuous operator
  `𝓢(ℝᵐ; ℂ_m) → 𝓢(ℝᵐ; ℂ_m)`; `schwartzDiracCLM` — the Dirac operator as a continuous operator,
  so that `L = −(d d')⁻¹ ∂²` is available from the right Dirac systems
  (`cfClassTransformSchwartzOfDirac`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset Filter Topology SchwartzMap LineDeriv
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The transform as a kernel integral -/

theorem cfClassTransform_eq_kernelIntegral (K : E × E → CliffordCoordVec m)
    (f : E → CliffordCoordVec m) :
    cfClassTransform m K f = fourierBesselConst m • kernelIntegral (cliffordCoordMulR m) K f :=
  rfl

/-! ## Theorem 6.2: the transform on `B_i(ℝᵐ) ⊗ ℂ_m` -/

theorem aestronglyMeasurable_cliffordCoordMul_kernel {K : E × E → CliffordCoordVec m}
    (hK : Continuous K) {f : E → CliffordCoordVec m} (hf : AEStronglyMeasurable f volume)
    (y : E) : AEStronglyMeasurable (fun x => cliffordCoordMul (K (x, y)) (f x)) volume :=
  Continuous.comp_aestronglyMeasurable₂ (g := fun a b => cliffordCoordMul a b)
    (cliffordCoordMulR m).continuous₂
    (hK.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable hf

/-- **[DBDS11, Theorem 6.2], the integrand**: for a continuous kernel with
`‖K(x, y)‖ ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ` and `f ∈ B_i(ℝᵐ) ⊗ ℂ_m`, `x ↦ K(x, y) f(x)` is integrable. -/
theorem integrable_cfClassTransform_of_bound {K : E × E → CliffordCoordVec m} (hK : Continuous K)
    {c : ℝ} {i : ℕ} (hb : ∀ x y : E, ‖K (x, y)‖ ≤ c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i)
    {f : E → CliffordCoordVec m} (hf : Integrable f)
    (hfi : Integrable fun x => (1 + ‖x‖) ^ i * ‖f x‖) (y : E) :
    Integrable fun x => cliffordCoordMul (K (x, y)) (f x) :=
  (hfi.const_mul (‖cliffordCoordMulR m‖ * c * (1 + ‖y‖) ^ i)).mono'
    (aestronglyMeasurable_cliffordCoordMul_kernel hK hf.aestronglyMeasurable y)
    (Eventually.of_forall fun x =>
      (norm_kernel_integrand_le (cliffordCoordMulR m) hb f x y).trans_eq (by ring))

/-- **[DBDS11, Theorem 6.2]**: for a continuous kernel with `‖K(x, y)‖ ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ`
and `f ∈ B_i(ℝᵐ) ⊗ ℂ_m`, the transform `T_K f` is a continuous function. -/
theorem continuous_cfClassTransform_of_bound {K : E × E → CliffordCoordVec m} (hK : Continuous K)
    {c : ℝ} {i : ℕ} (hb : ∀ x y : E, ‖K (x, y)‖ ≤ c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i)
    {f : E → CliffordCoordVec m} (hf : Integrable f)
    (hfi : Integrable fun x => (1 + ‖x‖) ^ i * ‖f x‖) :
    Continuous (cfClassTransform m K f) := by
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hb 0 0)
    simpa using this
  have hBc : 0 ≤ ‖cliffordCoordMulR m‖ * c := mul_nonneg (norm_nonneg (cliffordCoordMulR m)) hc
  suffices hcont : Continuous fun y => ∫ x, cliffordCoordMul (K (x, y)) (f x) from
    hcont.const_smul (fourierBesselConst m)
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have hball : ∀ y ∈ Metric.ball y₀ 1, 1 + ‖y‖ ≤ 2 + ‖y₀‖ := fun y hy => by
    have h1 : ‖y - y₀‖ < 1 := mem_ball_iff_norm.1 hy
    have h2 := norm_le_norm_add_norm_sub' y y₀
    linarith
  refine continuousAt_of_dominated (F := fun y x => cliffordCoordMul (K (x, y)) (f x))
    (bound := fun x => ‖cliffordCoordMulR m‖ * c * (2 + ‖y₀‖) ^ i * ((1 + ‖x‖) ^ i * ‖f x‖))
    (Eventually.of_forall fun y =>
      aestronglyMeasurable_cliffordCoordMul_kernel hK hf.aestronglyMeasurable y)
    (eventually_of_mem (Metric.ball_mem_nhds y₀ one_pos) fun y hy =>
      Eventually.of_forall fun x => ?_) (hfi.const_mul _)
    (Eventually.of_forall fun x => ?_)
  · refine (norm_kernel_integrand_le (cliffordCoordMulR m) hb f x y).trans ?_
    have h1 := hball y hy
    have h0 : 0 ≤ 1 + ‖y‖ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 h1 i) hBc) (by positivity)
  · exact ((cliffordCoordMulR m).continuous₂.comp
      ((hK.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)).continuousAt

/-! ## The transform on `𝓢(ℝᵐ; ℂ_m)` -/

theorem integrable_cfClassTransform {K : E × E → CliffordCoordVec m} (hK : K.HasTemperateGrowth)
    (f : CliffordSchwartz m) (y : E) :
    Integrable fun x => cliffordCoordMul (K (x, y)) (f x) :=
  integrable_kernel (cliffordCoordMulR m) hK f y

theorem contDiff_cfClassTransform {K : E × E → CliffordCoordVec m} (hK : K.HasTemperateGrowth)
    (f : CliffordSchwartz m) : ContDiff ℝ ∞ (cfClassTransform m K f) :=
  (contDiff_kernelIntegral (cliffordCoordMulR m) hK f).const_smul _

theorem cfClassTransform_add {K : E × E → CliffordCoordVec m} (hK : K.HasTemperateGrowth)
    (f g : CliffordSchwartz m) (y : E) :
    cfClassTransform m K (⇑(f + g)) y = cfClassTransform m K f y + cfClassTransform m K g y := by
  simp only [cfClassTransform, ← smul_add]
  rw [← integral_add (integrable_cfClassTransform hK f y) (integrable_cfClassTransform hK g y)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [cliffordCoordMul_add_right]

theorem cfClassTransform_smul (K : E × E → CliffordCoordVec m) (a : ℂ) (f : CliffordSchwartz m)
    (y : E) : cfClassTransform m K (⇑(a • f)) y = a • cfClassTransform m K f y := by
  simp only [cfClassTransform, smul_apply, cliffordCoordMul_smul_right,
    integral_smul]
  rw [smul_comm]

/-- **`T_K` on `𝓢(ℝᵐ; ℂ_m)`**, into the smooth functions. -/
def cfClassTransformC {K : E × E → CliffordCoordVec m} (hK : K.HasTemperateGrowth) :
    CliffordSchwartz m →ₗ[ℂ] cliffordSmoothFun m where
  toFun f := ⟨cfClassTransform m K f, mem_cliffordSmoothFun.2 (contDiff_cfClassTransform hK f)⟩
  map_add' f g := cliffordSmoothFun.ext fun y => by
    change cfClassTransform m K (⇑(f + g)) y = cfClassTransform m K f y + cfClassTransform m K g y
    exact cfClassTransform_add hK f g y
  map_smul' a f := cliffordSmoothFun.ext fun y => by
    change cfClassTransform m K (⇑(a • f)) y = a • cfClassTransform m K f y
    exact cfClassTransform_smul K a f y

@[simp]
theorem cfClassTransformC_apply {K : E × E → CliffordCoordVec m} (hK : K.HasTemperateGrowth)
    (f : CliffordSchwartz m) (y : E) : cfClassTransformC hK f y = cfClassTransform m K f y := rfl

/-! ## Proposition 6.5 -/

theorem schwartzDiracWeyl_dirac_apply (f : CliffordSchwartz m) (x : E) :
    (schwartzDiracWeyl m).dirac f x =
      ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ f x (unitVec j)) := by
  rw [← toSmoothC_apply, toSmoothC_dirac, smoothDiracWeylC_dirac_apply]
  rfl

theorem schwartzDiracWeyl_pos_apply (f : CliffordSchwartz m) (x : E) :
    (schwartzDiracWeyl m).pos f x = cliffordMulC (euclideanVec x) (f x) := by
  rw [← toSmoothC_apply, toSmoothC_pos, smoothDiracWeylC_pos_apply, sum_smul_cliffordMulC]
  rfl

theorem fderiv_cfClassTransform_apply {K : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (f : CliffordSchwartz m) (y v : E) :
    fderiv ℝ (cfClassTransform m K f) y v = fourierBesselConst m •
      ∫ x, cliffordCoordMul (fderiv ℝ K (x, y) (0, v)) (f x) := by
  rw [cfClassTransform_eq_kernelIntegral,
    fderiv_const_smul ((differentiable_kernelIntegral _ hK f) y), smul_apply,
    fderiv_kernelIntegral_apply _ hK f]
  rfl

/-- **[DBDS11, Proposition 6.5], the left system**: if `∑ⱼ eⱼ ∂_{yⱼ} K₊(x, y) = c K₋(x, y) x`,
then `∂_y T_{K₊}[f] = c T_{K₋}[x f]` for `f ∈ 𝓢(ℝᵐ; ℂ_m)`. -/
theorem dirac_cfClassTransformC {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {c : ℂ}
    (hL : ∀ x y : E, ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ Kp (x, y) (0, unitVec j)) =
      c • cliffordCoordMul (Km (x, y)) (cliffordC m (euclideanVec x)))
    (f : CliffordSchwartz m) :
    (smoothDiracWeylC m).dirac (cfClassTransformC hKp f) =
      c • cfClassTransformC hKm ((schwartzDiracWeyl m).pos f) := by
  refine cliffordSmoothFun.ext fun y => ?_
  rw [smoothDiracWeylC_dirac_apply, cliffordSmoothFun.smul_apply, cfClassTransformC_apply]
  have hd : ∀ j, fderiv ℝ (⇑(cfClassTransformC hKp f)) y (unitVec j) =
      fderiv ℝ (cfClassTransform m Kp f) y (unitVec j) := fun j => rfl
  have hint : ∀ j, Integrable fun x =>
      cliffordCoordMul (fderiv ℝ Kp (x, y) (0, unitVec j)) (f x) := fun j =>
    integrable_kernel (cliffordCoordMulR m) (hasTemperateGrowth_fderiv_apply hKp (0, unitVec j)) f y
  have hj : ∀ j, cliffordMulC (euclideanCliffordGenerator j)
      (fderiv ℝ (⇑(cfClassTransformC hKp f)) y (unitVec j)) = fourierBesselConst m •
        ∫ x, cliffordMulC (euclideanCliffordGenerator j)
          (cliffordCoordMul (fderiv ℝ Kp (x, y) (0, unitVec j)) (f x)) := fun j => by
    rw [hd, fderiv_cfClassTransform_apply hKp, ContinuousLinearMap.map_smul_of_tower,
      (cliffordMulC _).integral_comp_comm (hint j)]
  have hpt : ∀ x, ∑ j, cliffordMulC (euclideanCliffordGenerator j)
      (cliffordCoordMul (fderiv ℝ Kp (x, y) (0, unitVec j)) (f x)) =
      c • cliffordCoordMul (Km (x, y)) ((schwartzDiracWeyl m).pos f x) := fun x => by
    simp_rw [cliffordMulC_cliffordCoordMul]
    rw [← cliffordCoordMul_sum_left, hL, cliffordCoordMul_smul_left, cliffordCoordMul_assoc,
      cliffordCoordMul_cliffordC_left, schwartzDiracWeyl_pos_apply]
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.smul_sum,
    ← integral_finsetSum _ fun j _ => (cliffordMulC _).integrable_comp (hint j)]
  simp_rw [hpt]
  rw [integral_smul, cfClassTransform, smul_comm]

/-- **[DBDS11, Proposition 6.5], the right system**: if `∑ⱼ ∂_{xⱼ} K₊(x, y) eⱼ = d y K₋(x, y)`,
then `T_{K₊}[∂ₓ f] = −d y T_{K₋}[f]` for `f ∈ 𝓢(ℝᵐ; ℂ_m)`, by integration by parts. -/
theorem cfClassTransform_dirac {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {d : ℂ}
    (hR : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d • cliffordMulC (euclideanVec y) (Km (x, y)))
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m Kp ((schwartzDiracWeyl m).dirac f) y =
      -(d • cliffordMulC (euclideanVec y) (cfClassTransform m Km f y)) := by
  have hj : ∀ j x, cliffordCoordMul (Kp (x, y))
      (cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ f x (unitVec j))) =
      cliffordCoordMulR m (kernelMulRight Kp (euclideanCliffordGenerator j) (x, y))
        (fderiv ℝ f x (unitVec j)) := fun j x => by
    rw [cliffordCoordMulR_apply, kernelMulRight, cliffordCoordMul_assoc,
      cliffordCoordMul_cliffordC_left]
  have hint : ∀ j, Integrable (fun x => cliffordCoordMulR m (kernelMulRight Kp
      (euclideanCliffordGenerator j) (x, y)) (fderiv ℝ f x (unitVec j))) := fun j => by
    have := integrable_kernel (cliffordCoordMulR m)
      (hasTemperateGrowth_kernelMulRight hKp (euclideanCliffordGenerator j))
      (LineDeriv.lineDerivOp (unitVec j) f) y
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using this
  have hibp : ∀ j, ∫ x, cliffordCoordMulR m (kernelMulRight Kp
      (euclideanCliffordGenerator j) (x, y)) (fderiv ℝ f x (unitVec j)) =
      -∫ x, cliffordCoordMul (cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j))) (f x) := fun j => by
    rw [kernelIntegral_lineDeriv (cliffordCoordMulR m)
      (hasTemperateGrowth_kernelMulRight hKp (euclideanCliffordGenerator j)) f y (unitVec j)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [fderiv_kernelMulRight hKp, cliffordCoordMulR_apply]
  have hint2 : ∀ j, Integrable (fun x => cliffordCoordMul (cliffordCoordMul
      (fderiv ℝ Kp (x, y) (unitVec j, 0)) (cliffordC m (euclideanCliffordGenerator j))) (f x)) :=
    fun j => by
      have := integrable_kernel (cliffordCoordMulR m) (hasTemperateGrowth_kernelMulRight
        (hasTemperateGrowth_fderiv_apply hKp (unitVec j, 0)) (euclideanCliffordGenerator j)) f y
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [cliffordCoordMulR_apply, kernelMulRight]
  rw [cfClassTransform, cfClassTransform]
  simp_rw [schwartzDiracWeyl_dirac_apply, cliffordCoordMul_sum_right]
  simp_rw [hj]
  rw [integral_finsetSum _ fun j _ => hint j]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => hint2 j]
  simp_rw [← cliffordCoordMul_sum_left]
  simp_rw [hR, cliffordCoordMul_smul_left, ← cliffordMulC_cliffordCoordMul]
  rw [integral_smul, (cliffordMulC (euclideanVec y)).integral_comp_comm
    (integrable_cfClassTransform hKm f y), smul_neg, ContinuousLinearMap.map_smul_of_tower,
    smul_comm]

/-- **The Laplacian rule from the left systems**: with `∑ⱼ eⱼ ∂_{yⱼ} K₊ = c K₋ x` and
`∑ⱼ eⱼ ∂_{yⱼ} K₋ = c' K₊ x`, `∂_y² T_{K₊}[f] = c c' T_{K₊}[x² f]`, i.e.
`Δ_y T_{K₊}[f] = c c' T_{K₊}[|x|² f]`. -/
theorem dirac_dirac_cfClassTransformC {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {c c' : ℂ}
    (hLp : ∀ x y : E, ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ Kp (x, y) (0, unitVec j)) =
      c • cliffordCoordMul (Km (x, y)) (cliffordC m (euclideanVec x)))
    (hLm : ∀ x y : E, ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ Km (x, y) (0, unitVec j)) =
      c' • cliffordCoordMul (Kp (x, y)) (cliffordC m (euclideanVec x)))
    (f : CliffordSchwartz m) :
    (smoothDiracWeylC m).dirac ((smoothDiracWeylC m).dirac (cfClassTransformC hKp f)) =
      (c * c') •
        cfClassTransformC hKp ((schwartzDiracWeyl m).pos ((schwartzDiracWeyl m).pos f)) := by
  rw [dirac_cfClassTransformC hKp hKm hLp, map_smul, dirac_cfClassTransformC hKm hKp hLm,
    smul_smul]

/-- **[DBDS11, Proposition 6.5], the right system** as an operator identity. -/
theorem cfClassTransformC_dirac {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {d : ℂ}
    (hR : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d • cliffordMulC (euclideanVec y) (Km (x, y)))
    (f : CliffordSchwartz m) :
    cfClassTransformC hKp ((schwartzDiracWeyl m).dirac f) =
      -(d • (smoothDiracWeylC m).pos (cfClassTransformC hKm f)) :=
  cliffordSmoothFun.ext fun y => by
    rw [cfClassTransformC_apply, cfClassTransform_dirac hKp hKm hR, cliffordSmoothFun.neg_apply,
      cliffordSmoothFun.smul_apply, smoothDiracWeylC_pos_apply_eq, cfClassTransformC_apply]

/-- `y (y v) = −|y|² v`. -/
private theorem cliffordMulC_euclideanVec_self (y : E) (v : CliffordCoordVec m) :
    cliffordMulC (euclideanVec y) (cliffordMulC (euclideanVec y) v) =
      -(((‖y‖ ^ 2 : ℝ) : ℂ) • v) := by
  rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, euclideanVec_mul_self,
    Algebra.algebraMap_eq_smul_one, cliffordMulC_smul, cliffordMulC_one]
  simp [Complex.ofReal_neg, neg_smul]

/-- **The Laplacian rule**: with the right systems of `K₊` (constant `d`) and of `K₋`
(constant `d'`), `T_{K₊}[∂² f] = −d d' |y|² T_{K₊}[f]`, i.e. `T_{K₊}[Δ f] = d d' |y|² T_{K₊}[f]`. -/
theorem cfClassTransform_dirac_dirac {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {d d' : ℂ}
    (hRp : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d • cliffordMulC (euclideanVec y) (Km (x, y)))
    (hRm : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Km (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d' • cliffordMulC (euclideanVec y) (Kp (x, y)))
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m Kp ((schwartzDiracWeyl m).dirac ((schwartzDiracWeyl m).dirac f)) y =
      -((d * d') • ((‖y‖ ^ 2 : ℝ) : ℂ) • cfClassTransform m Kp f y) := by
  rw [cfClassTransform_dirac hKp hKm hRp, cfClassTransform_dirac hKm hKp hRm]
  simp only [map_neg, map_smul, cliffordMulC_euclideanVec_self, smul_neg, neg_neg, smul_smul,
    mul_assoc]

/-! ## Theorem 6.3: `𝓢(ℝᵐ; ℂ_m) → 𝓢(ℝᵐ; ℂ_m)` -/

variable (m) in
/-- **The Dirac operator `∂ = ∑ⱼ eⱼ ∂ⱼ` as a continuous operator on `𝓢(ℝᵐ; ℂ_m)`.** -/
def schwartzDiracCLM : CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  ∑ j, (postcompCLM (cliffordMulC (euclideanCliffordGenerator j))).comp
    (lineDerivOpCLM ℂ (CliffordSchwartz m) (unitVec j))

theorem schwartzDiracCLM_apply (f : CliffordSchwartz m) :
    schwartzDiracCLM m f = (schwartzDiracWeyl m).dirac f := by
  ext x
  rw [schwartzDiracWeyl_dirac_apply]
  simp [schwartzDiracCLM, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- **The weight identity** `(1 + |y|²)ᵃ T_K f = T_K((1 + L)ᵃ f)` from `|y|² T_K f = T_K(L f)`. -/
theorem one_add_norm_sq_pow_smul_cfClassTransform {K : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (L : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hL : ∀ (f : CliffordSchwartz m) (y : E),
      ((‖y‖ ^ 2 : ℝ) : ℂ) • cfClassTransform m K f y = cfClassTransform m K (L f) y)
    (a : ℕ) (f : CliffordSchwartz m) (y : E) :
    ((1 + ‖y‖ ^ 2) ^ a : ℝ) • cfClassTransform m K f y =
      cfClassTransform m K (((ContinuousLinearMap.id ℂ (CliffordSchwartz m) + L) ^ a) f) y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show ((1 + ‖y‖ ^ 2) ^ (a + 1) : ℝ) = (1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ a from pow_succ' _ _,
      mul_smul, ih, pow_succ' (ContinuousLinearMap.id ℂ (CliffordSchwartz m) + L) a,
      mul_apply_eq_comp, add_apply,
      ContinuousLinearMap.id_apply, cfClassTransform_add hK, add_smul, one_smul,
      ← Complex.coe_smul, hL]

/-- **The Schwartz bounds** of `T_K f`: `|y|ᵏ ‖Dⁿ T_K f(y)‖ ≤ C sup_{s} p(f)`. -/
theorem exists_bound_cfClassTransform {K : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (L : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hL : ∀ (f : CliffordSchwartz m) (y : E),
      ((‖y‖ ^ 2 : ℝ) : ℂ) • cfClassTransform m K f y = cfClassTransform m K (L f) y)
    (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (f : CliffordSchwartz m) (y : E),
      ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (cfClassTransform m K f) y‖ ≤
        C * s.sup (schwartzSeminormFamily ℂ E (CliffordCoordVec m)) f := by
  obtain ⟨N, C, hC0, hC⟩ :=
    exists_norm_iteratedFDeriv_kernelIntegral_le_of_le (cliffordCoordMulR m) hK n
  set a := k + 2 * n + N with ha
  set M := (ContinuousLinearMap.id ℂ (CliffordSchwartz m) + L) ^ a with hM
  obtain ⟨s₁, C₁, hC₁, h₁⟩ : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ g : CliffordSchwartz m, ∫ x, (1 + ‖x‖) ^ N * ‖g x‖ ≤
        C * s.sup (schwartzSeminormFamily ℂ E (CliffordCoordVec m)) g :=
    exists_integral_one_add_norm_pow_mul_le ℂ N
  set p := schwartzSeminormFamily ℂ E (CliffordCoordVec m)
  have hw := schwartz_withSeminorms ℂ E (CliffordCoordVec m)
  have hq : Continuous ((s₁.sup p).comp (M : CliffordSchwartz m →ₗ[ℂ] CliffordSchwartz m)) :=
    (hw.continuous_finsetSup_seminorm s₁).comp M.continuous
  obtain ⟨s₂, C₂, -, h₂⟩ := Seminorm.bound_of_continuous hw _ hq
  set W := ∑ i ∈ range (n + 1), (n.choose i : ℝ) * weightDerivConst a i
  have hW : 0 ≤ W := sum_nonneg fun i _ => mul_nonneg (by positivity) (weightDerivConst_nonneg a i)
  refine ⟨s₂, W * (|fourierBesselConst m| * C * (C₁ * C₂)), by positivity, fun f y => ?_⟩
  set I := ∫ x, (1 + ‖x‖) ^ N * ‖M f x‖
  have hdec := norm_pow_mul_iteratedFDeriv_le_of_weight (g := cfClassTransform m K f)
    (h := cfClassTransform m K (M f)) (a := a) (n := n) (k := k) (N := N) (by omega)
    (contDiff_cfClassTransform hK _) ?_ (C := |fourierBesselConst m| * C * I) ?_ y
  · refine hdec.trans ?_
    have hI := h₁ (M f)
    have hq2 : (s₁.sup p) (M f) ≤ C₂ * (s₂.sup p) f := by
      have := h₂ f
      exact this.trans_eq (by rw [smul_apply, NNReal.smul_def, smul_eq_mul])
    have hI' : I ≤ C₁ * (C₂ * (s₂.sup p) f) := hI.trans (mul_le_mul_of_nonneg_left hq2 hC₁)
    calc W * (|fourierBesselConst m| * C * I)
        ≤ W * (|fourierBesselConst m| * C * (C₁ * (C₂ * (s₂.sup p) f))) := by gcongr
      _ = _ := by ring
  · funext y'
    rw [hM, ← one_add_norm_sq_pow_smul_cfClassTransform hK L hL a f y', smul_smul, zpow_neg,
      zpow_natCast, inv_mul_cancel₀ (by positivity), one_smul]
  · intro j hj y'
    rw [cfClassTransform_eq_kernelIntegral, iteratedFDeriv_const_smul_apply
      (contDiff_infty.1 (contDiff_kernelIntegral _ hK _) j).contDiffAt, norm_smul,
      Real.norm_eq_abs]
    calc |fourierBesselConst m| * ‖iteratedFDeriv ℝ j
          (kernelIntegral (cliffordCoordMulR m) K (M f)) y'‖
        ≤ |fourierBesselConst m| * (C * (1 + ‖y'‖) ^ N * I) := by
          gcongr; exact hC j hj (M f) y'
      _ = _ := by ring

/-- **[DBDS11, Theorem 6.3], the first claim, for abstract kernels**: a kernel of temperate growth
with `|y|² T_K f = T_K(L f)` for a continuous operator `L` of `𝓢(ℝᵐ; ℂ_m)` gives a continuous
operator `T_K : 𝓢(ℝᵐ; ℂ_m) → 𝓢(ℝᵐ; ℂ_m)`. -/
def cfClassTransformSchwartz {K : E × E → CliffordCoordVec m} (hK : K.HasTemperateGrowth)
    (L : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hL : ∀ (f : CliffordSchwartz m) (y : E),
      ((‖y‖ ^ 2 : ℝ) : ℂ) • cfClassTransform m K f y = cfClassTransform m K (L f) y) :
    CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  SchwartzMap.mkCLM (fun f => cfClassTransform m K f)
    (fun f g y => cfClassTransform_add hK f g y)
    (fun a f y => by rw [RingHom.id_apply]; exact cfClassTransform_smul K a f y)
    (fun f => contDiff_cfClassTransform hK f)
    (fun n => exists_bound_cfClassTransform hK L hL n.1 n.2)

@[simp]
theorem cfClassTransformSchwartz_apply {K : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (L : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hL : ∀ (f : CliffordSchwartz m) (y : E),
      ((‖y‖ ^ 2 : ℝ) : ℂ) • cfClassTransform m K f y = cfClassTransform m K (L f) y)
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransformSchwartz hK L hL f y = cfClassTransform m K f y := rfl

/-- The weight identity from the right Dirac systems: `|y|² T_{K₊} f = T_{K₊}(L f)` with
`L = −(d d')⁻¹ ∂²`, `d d' ≠ 0`. -/
theorem norm_sq_smul_cfClassTransform_eq {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {d d' : ℂ} (hdd : d * d' ≠ 0)
    (hRp : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d • cliffordMulC (euclideanVec y) (Km (x, y)))
    (hRm : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Km (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d' • cliffordMulC (euclideanVec y) (Kp (x, y)))
    (f : CliffordSchwartz m) (y : E) :
    ((‖y‖ ^ 2 : ℝ) : ℂ) • cfClassTransform m Kp f y =
      cfClassTransform m Kp
        ((-(d * d')⁻¹ • (schwartzDiracCLM m).comp (schwartzDiracCLM m)) f) y := by
  rw [smul_apply, cfClassTransform_smul, ContinuousLinearMap.comp_apply,
    schwartzDiracCLM_apply, schwartzDiracCLM_apply,
    cfClassTransform_dirac_dirac hKp hKm hRp hRm, smul_neg, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ hdd, one_smul]

/-- **[DBDS11, Theorem 6.3], the first claim, from the Dirac systems**: kernels `K₊`, `K₋` of
temperate growth with the right Dirac systems `∑ⱼ ∂_{xⱼ} K₊ eⱼ = d y K₋`,
`∑ⱼ ∂_{xⱼ} K₋ eⱼ = d' y K₊`, `d d' ≠ 0`, give a continuous operator
`T_{K₊} : 𝓢(ℝᵐ; ℂ_m) → 𝓢(ℝᵐ; ℂ_m)`. -/
def cfClassTransformSchwartzOfDirac {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {d d' : ℂ} (hdd : d * d' ≠ 0)
    (hRp : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d • cliffordMulC (euclideanVec y) (Km (x, y)))
    (hRm : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Km (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d' • cliffordMulC (euclideanVec y) (Kp (x, y))) :
    CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  cfClassTransformSchwartz hKp _ (norm_sq_smul_cfClassTransform_eq hKp hKm hdd hRp hRm)

@[simp]
theorem cfClassTransformSchwartzOfDirac_apply {Kp Km : E × E → CliffordCoordVec m}
    (hKp : Kp.HasTemperateGrowth) (hKm : Km.HasTemperateGrowth) {d d' : ℂ} (hdd : d * d' ≠ 0)
    (hRp : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d • cliffordMulC (euclideanVec y) (Km (x, y)))
    (hRm : ∀ x y : E, ∑ j, cliffordCoordMul (fderiv ℝ Km (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      d' • cliffordMulC (euclideanVec y) (Kp (x, y)))
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransformSchwartzOfDirac hKp hKm hdd hRp hRm f y = cfClassTransform m Kp f y := rfl

/-! ## Uniqueness through the Clifford–Hermite basis -/

theorem continuous_cfClassTransform {K : E × E → CliffordCoordVec m} (hK : K.HasTemperateGrowth)
    (f : CliffordSchwartz m) : Continuous (cfClassTransform m K f) :=
  (contDiff_cfClassTransform hK f).continuous

/-- **`T_K f` grows at most polynomially** for `K` of temperate growth and `f` Schwartz. -/
theorem exists_norm_cfClassTransform_le {K : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (f : CliffordSchwartz m) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ y, ‖cfClassTransform m K f y‖ ≤ C * (1 + ‖y‖) ^ N := by
  obtain ⟨N, C, hC, hK⟩ := exists_norm_kernel_le hK
  set I := ∫ x, (1 + ‖x‖) ^ N * ‖f x‖
  have hI : 0 ≤ I := integral_nonneg fun x => by positivity
  refine ⟨N, |fourierBesselConst m| * (‖cliffordCoordMulR m‖ * C * I), by positivity, fun y => ?_⟩
  rw [cfClassTransform_eq_kernelIntegral, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr
  calc ‖kernelIntegral (cliffordCoordMulR m) K f y‖
      ≤ ∫ x, ‖cliffordCoordMulR m‖ * C * (1 + ‖y‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖) :=
        norm_integral_le_of_norm_le ((f.integrable_one_add_norm_pow_mul N).const_mul _)
          (Eventually.of_forall fun x => norm_kernel_integrand_le _ hK f x y)
    _ = ‖cliffordCoordMulR m‖ * C * I * (1 + ‖y‖) ^ N := by
        rw [integral_const_mul]; ring

/-- A Schwartz function paired with a continuous function of polynomial growth is integrable. -/
theorem integrable_inner_schwartz_of_bound (g : CliffordSchwartz m) {w : E → CliffordCoordVec m}
    (hw : Continuous w) {N : ℕ} {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C * (1 + ‖x‖) ^ N) :
    Integrable fun x => inner ℂ (g x) (w x) :=
  ((g.integrable_one_add_norm_pow_mul N).const_mul C).mono'
    (g.continuous.inner hw).aestronglyMeasurable (Eventually.of_forall fun x => by
      calc ‖inner ℂ (g x) (w x)‖ ≤ ‖g x‖ * ‖w x‖ := norm_inner_le_norm _ _
        _ ≤ ‖g x‖ * (C * (1 + ‖x‖) ^ N) := by gcongr; exact hb x
        _ = C * ((1 + ‖x‖) ^ N * ‖g x‖) := by ring)

/-- **A continuous `w` of polynomial growth orthogonal to every `φ_{s,P}` vanishes**, `m ≥ 1`. -/
theorem eq_zero_of_integral_inner_cliffordHermiteFunction (hm : 0 < m)
    {w : E → CliffordCoordVec m} (hw : Continuous w) {N : ℕ} {C : ℝ}
    (hb : ∀ x, ‖w x‖ ≤ C * (1 + ‖x‖) ^ N)
    (h : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      ∫ x, inner ℂ (cliffordHermiteFunction m s P x) (w x) = 0) : w = 0 := by
  have hspan : ∀ g ∈ cliffordHermiteSpan m, ∫ x, inner ℂ (g x) (w x) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨s, k, P, hP, rfl⟩ := hg
      exact h s k P hP
    | zero => simp
    | add g g' _ _ ih ih' =>
      simp only [add_apply, inner_add_left]
      rw [integral_add (integrable_inner_schwartz_of_bound g hw hb) (integrable_inner_schwartz_of_bound g' hw hb),
        ih, ih', add_zero]
    | smul c g _ ih =>
      simp only [smul_apply, inner_smul_left]
      rw [integral_const_mul, ih, mul_zero]
  have hg := (ClassicalAnalysis.gaussianSchwartz E).integrable_one_add_norm_pow_mul (2 * N)
  simp only [ClassicalAnalysis.gaussianSchwartz_apply, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hg
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  have hae := ae_eq_zero_of_integral_inner_gaussPoly hw.aestronglyMeasurable
    ((hg.const_mul (C ^ 2)).mono' ((by fun_prop : Continuous fun x : E =>
      Real.exp (-(‖x‖ ^ 2) / 2)).aestronglyMeasurable.mul
        (hw.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg _)]
      have h2 : ‖w x‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ (2 * N) := by
        rw [pow_mul', ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
      calc Real.exp (-(‖x‖ ^ 2) / 2) * ‖w x‖ ^ 2
          ≤ Real.exp (-(‖x‖ ^ 2) / 2) * (C ^ 2 * (1 + ‖x‖) ^ (2 * N)) := by gcongr
        _ = C ^ 2 * ((1 + ‖x‖) ^ (2 * N) * Real.exp (-‖x‖ ^ 2 / 2)) := by ring_nf))
    (fun Q => integrable_inner_schwartz_of_bound _ hw hb)
    (fun Q => hspan _ (gaussPoly_mem_cliffordHermiteSpan hm Q))
  exact (hw.ae_eq_iff_eq volume continuous_const).1 hae

/-- **Kernel uniqueness**: two kernels of temperate growth whose transforms agree on the span `𝒟`
of the Clifford–Hermite functions are equal, `m ≥ 1`. -/
theorem kernel_eq_of_cfClassTransform_eq (hm : 0 < m) {K₁ K₂ : E × E → CliffordCoordVec m}
    (h₁ : K₁.HasTemperateGrowth) (h₂ : K₂.HasTemperateGrowth)
    (h : ∀ f ∈ cliffordHermiteSpan m, ∀ y, cfClassTransform m K₁ f y = cfClassTransform m K₂ f y) :
    K₁ = K₂ := by
  funext p
  obtain ⟨x₀, y⟩ := p
  obtain ⟨N₁, C₁, hC₁, hb₁⟩ := exists_norm_kernel_le h₁
  obtain ⟨N₂, C₂, hC₂, hb₂⟩ := exists_norm_kernel_le h₂
  have hy : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hDc : Continuous fun x => K₁ (x, y) - K₂ (x, y) :=
    (h₁.1.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (h₂.1.continuous.comp (continuous_id.prodMk continuous_const))
  have hDb : ∀ x, ‖K₁ (x, y) - K₂ (x, y)‖ ≤
      ((C₁ + C₂) * (1 + ‖y‖) ^ max N₁ N₂) * (1 + ‖x‖) ^ max N₁ N₂ := fun x => by
    have hx : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have e₁ : ‖K₁ (x, y)‖ ≤ C₁ * (1 + ‖x‖) ^ max N₁ N₂ * (1 + ‖y‖) ^ max N₁ N₂ :=
      (hb₁ x y).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (le_max_left _ _)) hC₁) (pow_le_pow_right₀ hy (le_max_left _ _))
        (by positivity) (by positivity))
    have e₂ : ‖K₂ (x, y)‖ ≤ C₂ * (1 + ‖x‖) ^ max N₁ N₂ * (1 + ‖y‖) ^ max N₁ N₂ :=
      (hb₂ x y).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (le_max_right _ _)) hC₂) (pow_le_pow_right₀ hy (le_max_right _ _))
        (by positivity) (by positivity))
    calc ‖K₁ (x, y) - K₂ (x, y)‖ ≤ ‖K₁ (x, y)‖ + ‖K₂ (x, y)‖ := norm_sub_le _ _
      _ ≤ _ := by nlinarith
  set N := max N₁ N₂
  set C := (C₁ + C₂) * (1 + ‖y‖) ^ N
  have hC0 : 0 ≤ C := by positivity
  have hfbc : fourierBesselConst m ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hzero : ∀ f ∈ cliffordHermiteSpan m,
      ∫ x, cliffordCoordMul (K₁ (x, y) - K₂ (x, y)) (f x) = 0 := fun f hf => by
    have e := h f hf y
    rw [cfClassTransform, cfClassTransform] at e
    have e' := smul_right_injective _ hfbc e
    simp only [cliffordCoordMul_sub_left]
    rw [integral_sub (integrable_cfClassTransform h₁ f y) (integrable_cfClassTransform h₂ f y),
      e', sub_self]
  have hs : (EuclideanSpace.single (∅ : Finset (Fin m)) (1 : ℂ)) = cliffordC m 1 := by
    ext B
    rw [← euclideanCliffordBasis_empty, cliffordC_basis, PiLp.single_apply]
    simp [eq_comm]
  have hcoord : ∀ B : Finset (Fin m), (fun x => (K₁ (x, y) - K₂ (x, y)) B) = 0 := fun B => by
    have hproj : ∀ v : CliffordCoordVec m,
        (EuclideanSpace.proj B : CliffordCoordVec m →L[ℂ] ℂ) v = v B := fun v => rfl
    have hHc : Continuous fun x => (K₁ (x, y) - K₂ (x, y)) B :=
      (EuclideanSpace.proj B : CliffordCoordVec m →L[ℂ] ℂ).continuous.comp hDc
    have hpt : ∀ (p : MvPolynomial (Fin m) ℝ) (x : E),
        cliffordCoordMul (K₁ (x, y) - K₂ (x, y))
          (gaussPoly m (CliffordPolynomial.tmul (euclideanCliffordBasis m ∅) p) x) B =
        ((MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) *
          (K₁ (x, y) - K₂ (x, y)) B := fun p x => by
      rw [gaussPoly_tmul_basis_apply, cliffordCoordMul_smul_right, hs,
        cliffordCoordMul_cliffordC_one_right, PiLp.smul_apply, smul_eq_mul]
    have hFi : ∀ p : MvPolynomial (Fin m) ℝ, Integrable fun x =>
        cliffordCoordMul (K₁ (x, y) - K₂ (x, y))
          (gaussPoly m (CliffordPolynomial.tmul (euclideanCliffordBasis m ∅) p) x) := fun p => by
      simp only [cliffordCoordMul_sub_left]
      exact (integrable_cfClassTransform h₁ _ y).sub (integrable_cfClassTransform h₂ _ y)
    have hg := (ClassicalAnalysis.gaussianSchwartz E).integrable_one_add_norm_pow_mul (2 * N)
    simp only [ClassicalAnalysis.gaussianSchwartz_apply, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hg
    have hae := ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian_weighted (n := m)
      (H := fun x => (K₁ (x, y) - K₂ (x, y)) B) hHc.aestronglyMeasurable
      ((hg.const_mul (C ^ 2)).mono' ((by fun_prop : Continuous fun x : E =>
        Real.exp (-(‖x‖ ^ 2) / 2)).aestronglyMeasurable.mul (hHc.aestronglyMeasurable.norm.pow 2))
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (sq_nonneg _)]
          have h2 : ‖(K₁ (x, y) - K₂ (x, y)) B‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ (2 * N) := by
            rw [pow_mul', ← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((PiLp.norm_apply_le (K₁ (x, y) - K₂ (x, y)) B).trans (hDb x)) 2
          calc Real.exp (-(‖x‖ ^ 2) / 2) * ‖(K₁ (x, y) - K₂ (x, y)) B‖ ^ 2
              ≤ Real.exp (-(‖x‖ ^ 2) / 2) * (C ^ 2 * (1 + ‖x‖) ^ (2 * N)) := by gcongr
            _ = C ^ 2 * ((1 + ‖x‖) ^ (2 * N) * Real.exp (-‖x‖ ^ 2 / 2)) := by ring_nf))
      (fun p => by
        have := (EuclideanSpace.proj B : CliffordCoordVec m →L[ℂ] ℂ).integrable_comp (hFi p)
        simpa only [hproj, hpt] using this)
      (fun p => by
        have hz := hzero _ (gaussPoly_mem_cliffordHermiteSpan hm
          (CliffordPolynomial.tmul (euclideanCliffordBasis m ∅) p))
        have := (EuclideanSpace.proj B : CliffordCoordVec m →L[ℂ] ℂ).integral_comp_comm (hFi p)
        rw [hz, map_zero] at this
        simpa only [hproj, hpt] using this)
    exact (hHc.ae_eq_iff_eq volume continuous_const).1 hae
  refine sub_eq_zero.1 ?_
  ext B
  exact congrFun (hcoord B) x₀

/-! ## Formal adjoints, the spectrum, and Theorem 6.3's inverse -/

/-- `K'` is the **adjoint kernel** of `K`: `⟪K(x, y) a, b⟫ = ⟪a, K'(y, x) b⟫` in `ℂ_m`. -/
def IsKernelAdjoint (K K' : E × E → CliffordCoordVec m) : Prop :=
  ∀ (x y : E) (a b : CliffordCoordVec m),
    inner ℂ (cliffordCoordMul (K (x, y)) a) b = inner ℂ a (cliffordCoordMul (K' (y, x)) b)

theorem IsKernelAdjoint.symm {K K' : E × E → CliffordCoordVec m} (h : IsKernelAdjoint K K') :
    IsKernelAdjoint K' K := fun x y a b => by
  rw [← inner_conj_symm, ← h y x b a, inner_conj_symm]

/-- `T_K` acts on the Clifford–Hermite functions by the eigenvalues `ev s k`:
`T_K φ_{s,P} = ev(s, k) φ_{s,P}` for `P ∈ M_k`. -/
def IsCliffordHermiteEigen (K : E × E → CliffordCoordVec m) (ev : ℕ → ℕ → ℂ) : Prop :=
  ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k, ∀ y,
    cfClassTransform m K (cliffordHermiteFunction m s P) y =
      ev s k • cliffordHermiteFunction m s P y

theorem integrable_inner_cfClassTransform_kernel {K : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (f g : CliffordSchwartz m) :
    Integrable (Function.uncurry fun x y => inner ℂ (cliffordCoordMul (K (x, y)) (f x)) (g y))
      ((volume : Measure E).prod volume) := by
  obtain ⟨N, C, -, hb⟩ := exists_norm_kernel_le hK
  have hb' := ((f.integrable_one_add_norm_pow_mul N).const_mul (‖cliffordCoordMulR m‖ * C)).mul_prod
    (g.integrable_one_add_norm_pow_mul N)
  refine hb'.mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact (((cliffordCoordMulR m).continuous₂.comp (hK.1.continuous.prodMk
      (f.continuous.comp continuous_fst))).inner
        (g.continuous.comp continuous_snd)).aestronglyMeasurable
  · obtain ⟨x, y⟩ := p
    calc ‖inner ℂ (cliffordCoordMul (K (x, y)) (f x)) (g y)‖
        ≤ ‖cliffordCoordMulR m (K (x, y)) (f x)‖ * ‖g y‖ := norm_inner_le_norm _ _
      _ ≤ ‖cliffordCoordMulR m‖ * C * (1 + ‖y‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖) * ‖g y‖ := by
          gcongr; exact norm_kernel_integrand_le _ hb f x y
      _ = _ := by ring

/-- **The formal adjoint**: `∫ ⟪T_K f, g⟫ = ∫ ⟪f, T_{K'} g⟫` for Schwartz `f`, `g`, by Fubini. -/
theorem integral_inner_cfClassTransform {K K' : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (hK' : K'.HasTemperateGrowth) (hadj : IsKernelAdjoint K K')
    (f g : CliffordSchwartz m) :
    ∫ y, inner ℂ (cfClassTransform m K f y) (g y) =
      ∫ x, inner ℂ (f x) (cfClassTransform m K' g x) := by
  have hl : ∀ y, inner ℂ (cfClassTransform m K f y) (g y) = (fourierBesselConst m : ℂ) *
      ∫ x, inner ℂ (cliffordCoordMul (K (x, y)) (f x)) (g y) := fun y => by
    rw [cfClassTransform, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
      inner_integral_left_eq_integral_inner (integrable_cfClassTransform hK f y)]
  have hr : ∀ x, inner ℂ (f x) (cfClassTransform m K' g x) = (fourierBesselConst m : ℂ) *
      ∫ y, inner ℂ (cliffordCoordMul (K (x, y)) (f x)) (g y) := fun x => by
    rw [cfClassTransform, ← Complex.coe_smul, inner_smul_right,
      ← integral_inner (integrable_cfClassTransform hK' g x)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => (hadj x y (f x) (g y)).symm)
  simp only [hl, hr]
  rw [integral_const_mul, integral_const_mul,
    integral_integral_swap (integrable_inner_cfClassTransform_kernel hK f g)]

/-- `∫ ⟪φ_{t,Q}, φ_{s,P}⟫ = 0` for `(t, l) ≠ (s, k)`. -/
theorem integral_inner_cliffordHermiteFunction_eq_zero {s t k l : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hQ : Q ∈ homogeneousMonogenicSubmodule m l)
    (hne : (t, l) ≠ (s, k)) :
    ∫ x, inner ℂ (cliffordHermiteFunction m t Q x) (cliffordHermiteFunction m s P x) = 0 := by
  rw [← SchwartzMap.inner_toL2_toL2_eq _ _ volume]
  exact cliffordHermitePiece_orthogonalFamily hne
    ⟨_, cliffordHermiteFunctionL2_mem_piece hQ⟩ ⟨_, cliffordHermiteFunctionL2_mem_piece hP⟩

/-- **The adjoint acts by the conjugate eigenvalues**: if `T_K φ_{s,P} = ev(s, k) φ_{s,P}` and `K'`
is the adjoint kernel, then `T_{K'} φ_{s,P} = conj(ev(s, k)) φ_{s,P}`. -/
theorem IsCliffordHermiteEigen.adjoint (hm : 0 < m) {K K' : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (hK' : K'.HasTemperateGrowth) (hadj : IsKernelAdjoint K K')
    {ev : ℕ → ℕ → ℂ} (heig : IsCliffordHermiteEigen K ev) :
    IsCliffordHermiteEigen K' fun s k => starRingEnd ℂ (ev s k) := by
  intro s k P hP
  have hφ0 := fun x => norm_le_seminorm ℝ (cliffordHermiteFunction m s P) x
  obtain ⟨N, C, hC, hb⟩ := exists_norm_cfClassTransform_le hK' (cliffordHermiteFunction m s P)
  set c := starRingEnd ℂ (ev s k)
  set S := SchwartzMap.seminorm ℝ 0 0 (cliffordHermiteFunction m s P)
  have hS : 0 ≤ S := apply_nonneg _ _
  have hcφ : Continuous fun y => c • cliffordHermiteFunction m s P y :=
    (cliffordHermiteFunction m s P).continuous.const_smul c
  have hwc : Continuous fun y => cfClassTransform m K' (cliffordHermiteFunction m s P) y -
      c • cliffordHermiteFunction m s P y :=
    (continuous_cfClassTransform hK' _).sub hcφ
  have hwb : ∀ x, ‖cfClassTransform m K' (cliffordHermiteFunction m s P) x -
      c • cliffordHermiteFunction m s P x‖ ≤ (C + ‖c‖ * S) * (1 + ‖x‖) ^ N := fun x => by
    have hx : (1 : ℝ) ≤ (1 + ‖x‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg x])
    calc _ ≤ ‖cfClassTransform m K' (cliffordHermiteFunction m s P) x‖ +
          ‖c • cliffordHermiteFunction m s P x‖ := norm_sub_le _ _
      _ ≤ C * (1 + ‖x‖) ^ N + ‖c‖ * S * (1 + ‖x‖) ^ N := by
          rw [norm_smul]
          refine add_le_add (hb x) ?_
          calc ‖c‖ * ‖cliffordHermiteFunction m s P x‖ ≤ ‖c‖ * S :=
                mul_le_mul_of_nonneg_left (hφ0 x) (norm_nonneg _)
            _ ≤ ‖c‖ * S * (1 + ‖x‖) ^ N := le_mul_of_one_le_right (by positivity) hx
      _ = _ := by ring
  have hw0 := eq_zero_of_integral_inner_cliffordHermiteFunction hm hwc hwb fun t l Q hQ => by
    have h1 : ∫ x, inner ℂ (cliffordHermiteFunction m t Q x)
          (cfClassTransform m K' (cliffordHermiteFunction m s P) x) =
        starRingEnd ℂ (ev t l) * ∫ x, inner ℂ (cliffordHermiteFunction m t Q x)
          (cliffordHermiteFunction m s P x) := by
      rw [← integral_inner_cfClassTransform hK hK' hadj]
      simp_rw [heig t l Q hQ, inner_smul_left]
      rw [integral_const_mul]
    have hi1 : Integrable fun x => inner ℂ (cliffordHermiteFunction m t Q x)
        (cfClassTransform m K' (cliffordHermiteFunction m s P) x) :=
      integrable_inner_schwartz_of_bound _ (continuous_cfClassTransform hK' _) hb
    have hi2 : Integrable fun x => inner ℂ (cliffordHermiteFunction m t Q x)
        (c • cliffordHermiteFunction m s P x) :=
      integrable_inner_schwartz_of_bound _ hcφ
        (N := 0) (C := ‖c‖ * S) fun x => by
          rw [pow_zero, mul_one, norm_smul]
          exact mul_le_mul_of_nonneg_left (hφ0 x) (norm_nonneg _)
    simp only [inner_sub_right]
    rw [integral_sub hi1 hi2, h1]
    simp_rw [inner_smul_right]
    rw [integral_const_mul]
    by_cases hsk : (t, l) = (s, k)
    · simp only [Prod.mk.injEq] at hsk
      rw [hsk.1, hsk.2, sub_self]
    · rw [integral_inner_cliffordHermiteFunction_eq_zero hP hQ hsk, mul_zero, mul_zero,
        sub_self]
  intro y
  have := congrFun hw0 y
  simpa only [Pi.zero_apply, sub_eq_zero] using this

/-- **[DBDS11, Theorem 6.3], the inverse, for abstract kernels**: if `T_{K₁}`, `T_{K₂}` act on the
Clifford–Hermite functions by eigenvalues with `ev₁ ev₂ = 1`, have adjoint kernels, and `T_{K₂}`
maps `𝓢` to `𝓢` (`T₂`), then `T_{K₁}(T_{K₂} f) = f` for every Schwartz `f`. -/
theorem cfClassTransform_comp_eq_self (hm : 0 < m)
    {K₁ K₁' K₂ K₂' : E × E → CliffordCoordVec m} (h₁ : K₁.HasTemperateGrowth)
    (h₁' : K₁'.HasTemperateGrowth) (h₂ : K₂.HasTemperateGrowth) (h₂' : K₂'.HasTemperateGrowth)
    (hadj₁ : IsKernelAdjoint K₁ K₁') (hadj₂ : IsKernelAdjoint K₂ K₂') {ev₁ ev₂ : ℕ → ℕ → ℂ}
    (heig₁ : IsCliffordHermiteEigen K₁ ev₁) (heig₂ : IsCliffordHermiteEigen K₂ ev₂)
    (hev : ∀ s k, ev₁ s k * ev₂ s k = 1) (T₂ : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hT₂ : ∀ f y, T₂ f y = cfClassTransform m K₂ f y) (f : CliffordSchwartz m) :
    cfClassTransform m K₁ (T₂ f) = f := by
  obtain ⟨N, C, hC, hb⟩ := exists_norm_cfClassTransform_le h₁ (T₂ f)
  set S := SchwartzMap.seminorm ℝ 0 0 f
  have hS : 0 ≤ S := apply_nonneg _ _
  have hwc : Continuous fun y => cfClassTransform m K₁ (T₂ f) y - f y :=
    (continuous_cfClassTransform h₁ _).sub f.continuous
  have hwb : ∀ x, ‖cfClassTransform m K₁ (T₂ f) x - f x‖ ≤ (C + S) * (1 + ‖x‖) ^ N := fun x => by
    have hx : (1 : ℝ) ≤ (1 + ‖x‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg x])
    calc _ ≤ ‖cfClassTransform m K₁ (T₂ f) x‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ C * (1 + ‖x‖) ^ N + S * (1 + ‖x‖) ^ N :=
          add_le_add (hb x) ((norm_le_seminorm ℝ f x).trans (le_mul_of_one_le_right hS hx))
      _ = _ := by ring
  have heig₁' := heig₁.adjoint hm h₁ h₁' hadj₁
  have heig₂' := heig₂.adjoint hm h₂ h₂' hadj₂
  have hw0 := eq_zero_of_integral_inner_cliffordHermiteFunction hm hwc hwb fun t l Q hQ => by
    have e1 : ∫ x, inner ℂ (cliffordHermiteFunction m t Q x) (cfClassTransform m K₁ (T₂ f) x) =
        ev₁ t l * ∫ x, inner ℂ (cliffordHermiteFunction m t Q x) (T₂ f x) := by
      rw [← integral_inner_cfClassTransform h₁' h₁ hadj₁.symm]
      simp_rw [heig₁' t l Q hQ, inner_smul_left, Complex.conj_conj]
      rw [integral_const_mul]
    have e2 : ∫ x, inner ℂ (cliffordHermiteFunction m t Q x) (T₂ f x) =
        ev₂ t l * ∫ x, inner ℂ (cliffordHermiteFunction m t Q x) (f x) := by
      rw [integral_congr_ae (Eventually.of_forall fun x => by rw [hT₂ f x])]
      rw [← integral_inner_cfClassTransform h₂' h₂ hadj₂.symm]
      simp_rw [heig₂' t l Q hQ, inner_smul_left, Complex.conj_conj]
      rw [integral_const_mul]
    have hi1 : Integrable fun x => inner ℂ (cliffordHermiteFunction m t Q x)
        (cfClassTransform m K₁ (T₂ f) x) :=
      integrable_inner_schwartz_of_bound _ (continuous_cfClassTransform h₁ _) hb
    have hi2 : Integrable fun x => inner ℂ (cliffordHermiteFunction m t Q x) (f x) :=
      integrable_inner_schwartz_of_bound _ f.continuous (N := 0) (C := S) fun x => by
        rw [pow_zero, mul_one]; exact norm_le_seminorm ℝ f x
    simp only [inner_sub_right]
    rw [integral_sub hi1 hi2, e1, e2, ← mul_assoc, hev, one_mul, sub_self]
  funext y
  have := congrFun hw0 y
  simpa only [Pi.zero_apply, sub_eq_zero] using this

/-! ## Theorem 6.4: `L²` -/

/-- **The multiplier on `L²`** of a bounded family of eigenvalues on the pieces `𝒱_{s,k}`. -/
def cliffordHermiteMultiplier (hm : 0 < m) {ev : ℕ → ℕ → ℂ} {C : ℝ} (hC : ∀ s k, ‖ev s k‖ ≤ C) :
    ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  hilbertSumMultiplier (cliffordHermitePiece_isHilbertSum hm) (c := fun i => ev i.1 i.2) (C := C)
    fun i => hC i.1 i.2

theorem norm_cliffordHermiteMultiplier_apply_le (hm : 0 < m) {ev : ℕ → ℕ → ℂ} {C : ℝ}
    (hC : ∀ s k, ‖ev s k‖ ≤ C) (u : ComplexCliffordL2 m) :
    ‖cliffordHermiteMultiplier hm hC u‖ ≤ max C 0 * ‖u‖ :=
  norm_hilbertSumMultiplier_apply_le _ _ u

/-- **The multiplier is isometric when every eigenvalue has modulus one.** -/
theorem norm_cliffordHermiteMultiplier_apply (hm : 0 < m) {ev : ℕ → ℕ → ℂ}
    (h1 : ∀ s k, ‖ev s k‖ = 1) (u : ComplexCliffordL2 m) :
    ‖cliffordHermiteMultiplier hm (C := 1) (fun s k => (h1 s k).le) u‖ = ‖u‖ := by
  set hV := cliffordHermitePiece_isHilbertSum (m := m) hm
  have hC' : ∀ i : ℕ × ℕ, ‖starRingEnd ℂ (ev i.1 i.2)‖ ≤ 1 := fun i => by
    rw [RCLike.norm_conj]; exact (h1 i.1 i.2).le
  have hc : ∀ i : ℕ × ℕ, ‖ev i.1 i.2‖ ≤ 1 := fun i => (h1 i.1 i.2).le
  set M := hilbertSumMultiplier hV (c := fun i => ev i.1 i.2) hc
  change ‖M u‖ = ‖u‖
  set M' := hilbertSumMultiplier hV (c := fun i => starRingEnd ℂ (ev i.1 i.2)) hC'
  have hMM : M'.comp M = ContinuousLinearMap.id ℂ _ :=
    continuousLinearMap_ext_of_isHilbertSum hV fun i v hv => by
      rw [ContinuousLinearMap.comp_apply,
        hilbertSumMultiplier_of_mem hV hc hv, map_smul, hilbertSumMultiplier_of_mem hV hC' hv,
        smul_smul, ContinuousLinearMap.id_apply, mul_comm, RCLike.conj_mul, h1]
      simp
  have hinner : inner ℂ (M u) (M u) = inner ℂ u u := by
    rw [show inner ℂ (M u) (M u) = inner ℂ u (M' (M u)) from
      inner_hilbertSumMultiplier hV hc hC' u (M u)]
    rw [← ContinuousLinearMap.comp_apply, hMM, ContinuousLinearMap.id_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have h2 : ‖M u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **The multiplier agrees with `T_K` on Schwartz functions**: `M_{ev} f = T_K f` in `L²` when
`T_K` acts on the Clifford–Hermite functions by `ev`, has an adjoint kernel, and maps `𝓢` to `𝓢`
(`T`). -/
theorem cliffordHermiteMultiplier_toLp (hm : 0 < m) {K K' : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (hK' : K'.HasTemperateGrowth) (hadj : IsKernelAdjoint K K')
    {ev : ℕ → ℕ → ℂ} (heig : IsCliffordHermiteEigen K ev) {C : ℝ} (hC : ∀ s k, ‖ev s k‖ ≤ C)
    (T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m) (hT : ∀ f y, T f y = cfClassTransform m K f y)
    (f : CliffordSchwartz m) :
    cliffordHermiteMultiplier hm hC (f.toLp 2) = (T f).toLp 2 := by
  set hV := cliffordHermitePiece_isHilbertSum (m := m) hm
  have hc : ∀ i : ℕ × ℕ, ‖ev i.1 i.2‖ ≤ C := fun i => hC i.1 i.2
  have hC' : ∀ i : ℕ × ℕ, ‖starRingEnd ℂ (ev i.1 i.2)‖ ≤ C := fun i => by
    rw [RCLike.norm_conj]; exact hC i.1 i.2
  have heig' := heig.adjoint hm hK hK' hadj
  set M := hilbertSumMultiplier hV (c := fun i => ev i.1 i.2) hc
  change M (f.toLp 2 volume) = (T f).toLp 2 volume
  have key : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      inner ℂ (cliffordHermiteFunctionL2 m s P) ((T f).toLp 2 volume - M (f.toLp 2 volume)) =
        0 := by
    intro s k P hP
    have e1 : inner ℂ (cliffordHermiteFunctionL2 m s P) ((T f).toLp 2 volume) =
        ev s k * ∫ x, inner ℂ (cliffordHermiteFunction m s P x) (f x) := by
      rw [cliffordHermiteFunctionL2_apply, SchwartzMap.inner_toL2_toL2_eq _ _ volume,
        integral_congr_ae (Eventually.of_forall fun x => by rw [hT f x]),
        ← integral_inner_cfClassTransform hK' hK hadj.symm (cliffordHermiteFunction m s P) f]
      simp_rw [heig' s k P hP, inner_smul_left, Complex.conj_conj]
      rw [integral_const_mul]
    have e2 : inner ℂ (cliffordHermiteFunctionL2 m s P) (M (f.toLp 2 volume)) =
        ev s k * ∫ x, inner ℂ (cliffordHermiteFunction m s P x) (f x) := by
      rw [← inner_conj_symm, inner_hilbertSumMultiplier hV hc hC' (f.toLp 2 volume),
        hilbertSumMultiplier_of_mem hV hC' (cliffordHermiteFunctionL2_mem_piece hP),
        inner_smul_right, map_mul, Complex.conj_conj, inner_conj_symm,
        cliffordHermiteFunctionL2_apply, SchwartzMap.inner_toL2_toL2_eq _ _ volume]
    rw [inner_sub_right, e1, e2, sub_self]
  exact (sub_eq_zero.1 (eq_zero_of_inner_cliffordHermiteFunctionL2 hm key)).symm

/-- **[DBDS11, Theorem 6.4], boundedness, for abstract kernels**: bounded eigenvalues
`‖ev(s, k)‖ ≤ C` give `‖T_K f‖₂ ≤ C ‖f‖₂` on `𝓢`, and `T_K` extends to a continuous operator on
`L²(ℝᵐ) ⊗ ℂ_m` of norm `≤ C`. -/
theorem exists_L2_extension (hm : 0 < m) {K K' : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (hK' : K'.HasTemperateGrowth) (hadj : IsKernelAdjoint K K')
    {ev : ℕ → ℕ → ℂ} (heig : IsCliffordHermiteEigen K ev) {C : ℝ} (hC : ∀ s k, ‖ev s k‖ ≤ C)
    (T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hT : ∀ f y, T f y = cfClassTransform m K f y) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) = (T f).toLp 2) ∧
        ∀ u, ‖U u‖ ≤ max C 0 * ‖u‖ :=
  ⟨cliffordHermiteMultiplier hm hC,
    cliffordHermiteMultiplier_toLp hm hK hK' hadj heig hC T hT,
    norm_cliffordHermiteMultiplier_apply_le hm hC⟩

/-- **[DBDS11, Theorem 6.4], unitarity, for abstract kernels**: eigenvalues of modulus one give
an isometric extension to `L²(ℝᵐ) ⊗ ℂ_m`, and `‖T_K f‖₂ = ‖f‖₂` on `𝓢`. -/
theorem exists_L2_isometry (hm : 0 < m) {K K' : E × E → CliffordCoordVec m}
    (hK : K.HasTemperateGrowth) (hK' : K'.HasTemperateGrowth) (hadj : IsKernelAdjoint K K')
    {ev : ℕ → ℕ → ℂ} (heig : IsCliffordHermiteEigen K ev) (h1 : ∀ s k, ‖ev s k‖ = 1)
    (T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hT : ∀ f y, T f y = cfClassTransform m K f y) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) = (T f).toLp 2) ∧ ∀ u, ‖U u‖ = ‖u‖ :=
  ⟨cliffordHermiteMultiplier hm (C := 1) (fun s k => (h1 s k).le),
    cliffordHermiteMultiplier_toLp hm hK hK' hadj heig _ T hT,
    norm_cliffordHermiteMultiplier_apply hm h1⟩

/-- **The eigenvalues bound any `L²` bound**: if `‖T_K f‖₂ ≤ C ‖f‖₂` on `𝓢` then
`‖ev(s, k)‖ ≤ C` at every `(s, k)` with a nonzero `φ_{s,P}`. -/
theorem norm_eigen_le_of_L2_bound {K : E × E → CliffordCoordVec m} {ev : ℕ → ℕ → ℂ}
    (heig : IsCliffordHermiteEigen K ev) (T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hT : ∀ f y, T f y = cfClassTransform m K f y) {C : ℝ}
    (hb : ∀ f : CliffordSchwartz m, ‖(T f).toLp 2‖ ≤ C * ‖f.toLp 2‖) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hφ : cliffordHermiteFunction m s P ≠ 0) : ‖ev s k‖ ≤ C := by
  set φ := cliffordHermiteFunction m s P
  have hTφ : T φ = ev s k • φ := SchwartzMap.ext fun y => by
    rw [hT, heig s k P hP y, smul_apply]
  have hpos : 0 < ‖φ.toLp 2‖ := by
    refine norm_pos_iff.2 fun h0 => hφ ?_
    have h1 := SchwartzMap.coeFn_toLp φ 2 volume
    rw [h0] at h1
    have hae : (φ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume] 0 :=
      h1.symm.trans (Lp.coeFn_zero _ _ _)
    refine SchwartzMap.ext fun y => ?_
    have := congrFun ((φ.continuous.ae_eq_iff_eq volume continuous_const).1 hae) y
    simpa using this
  have h := hb φ
  rw [hTφ, show (ev s k • φ).toLp 2 volume = ev s k • φ.toLp 2 volume from rfl, norm_smul] at h
  exact le_of_mul_le_mul_right h hpos

/-- **[DBDS11, Theorem 6.4], unboundedness, for abstract kernels**: if the eigenvalues at nonzero
Clifford–Hermite functions are unbounded, `T_K` has no continuous extension to `L²`. -/
theorem not_exists_L2_bound {K : E × E → CliffordCoordVec m} {ev : ℕ → ℕ → ℂ}
    (heig : IsCliffordHermiteEigen K ev) (T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hT : ∀ f y, T f y = cfClassTransform m K f y)
    (hun : ∀ C : ℝ, ∃ s k, ∃ P ∈ homogeneousMonogenicSubmodule m k,
      cliffordHermiteFunction m s P ≠ 0 ∧ C < ‖ev s k‖) :
    ¬ ∃ C : ℝ, ∀ f : CliffordSchwartz m, ‖(T f).toLp 2‖ ≤ C * ‖f.toLp 2‖ := by
  rintro ⟨C, hb⟩
  obtain ⟨s, k, P, hP, hφ, hlt⟩ := hun C
  exact absurd (norm_eigen_le_of_L2_bound heig T hT hb hP hφ) (not_le.2 hlt)

end CliffordAnalysis
