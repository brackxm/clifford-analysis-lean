/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierKernel
public import CliffordAnalysis.Transform.FourierBesselTransform
public import ClassicalAnalysis.Fourier.CylindricalRiemannLebesgue

/-!
# The cylindrical Fourier transform

[BDeSS10b, §4, pp. 5–7].  The cylindrical Fourier transform

`𝓕_cyl[f](ξ) = (2π)^{−m/2} ∫_{ℝᵐ} e^{x ∧ ξ} f(x) dV(x)`

of a `ℂ_m`-valued function (`cylFourier`), the kernel `e^{x ∧ ξ}` of
`Transform/CylindricalFourierKernel.lean` acting by left Clifford multiplication.

## Main results

* `cylFourier_integrable` — **Theorem 2**: for `f ∈ L₁(ℝᵐ)`, `m ≥ 2`, `𝓕_cyl[f]` is bounded,
  continuous and tends to `0` at infinity, with `‖𝓕_cyl[f]‖_∞ ≤ 2(2/π)^{m/2} ‖f‖₁`; the sharper
  `‖𝓕_cyl[f]‖_∞ ≤ (2π)^{−m/2} ‖f‖₁` (`norm_cylFourier_le`) holds since the kernel acts
  isometrically.  The limit at infinity is the cylindrical Riemann–Lebesgue lemma: along a
  sequence `ξₖ = ρₖηₖ`, `ηₖ → η`, reflections `Qₖ → 1` carry `η` to `ηₖ`, and the transform splits
  into the integrals `∫ cos(ρ|x ∧ η|) f(Qₖx)`, `∫ sin(ρ|x ∧ η|) cᵢⱼ(x) f(Qₖx)` with bounded `cᵢⱼ`,
  which tend to `0` by `ClassicalAnalysis/Fourier/CylindricalRiemannLebesgue.lean`.
* `cylFourier_dirac`, `cylFourier_pos` — **Proposition 2**, the differentiation and
  multiplication rules for Schwartz functions:
  `𝓕_cyl[∂f](ξ) = −ξ 𝓕_cyl[f](−ξ) + (2 − m)(2π)^{−m/2} ξ ∫ sinc|x ∧ ξ| f(x) dx`,
  `𝓕_cyl[x f](ξ) = −∂_ξ[𝓕_cyl[f](−ξ)] + (2 − m)(2π)^{−m/2} ∫ sinc|x ∧ ξ| x f(x) dx`.
* `cylFourier_comp_neg` — `𝓕_cyl[f(−x)](ξ) = 𝓕_cyl[f](−ξ)`.
* `cylFourier_two` — **in dimension two the cylindrical transform is the Clifford–Fourier transform
  `𝓕_{𝓗^−}` of [BDeSS06]**, whose kernel is `exp(x ∧ ξ) = exp(−ξ ∧ x)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

variable (m) in
/-- **The cylindrical Fourier transform** `𝓕_cyl[f](ξ) = (2π)^{−m/2} ∫ e^{x ∧ ξ} f(x) dx`
(Definition 1). -/
def cylFourier (f : E → CliffordCoordVec m) (ξ : E) : CliffordCoordVec m :=
  fourierBesselConst m • ∫ x, cliffordCoordMul (cylKernel m (x, ξ)) (f x)

theorem cliffordCoordMul_cylKernel (p : E × E) (v : CliffordCoordVec m) :
    cliffordCoordMul (cylKernel m p) v = cliffordMulC (cylKernelR p.1 p.2) v :=
  cliffordCoordMul_cliffordC_left _ _

theorem cylFourier_eq (f : E → CliffordCoordVec m) (ξ : E) :
    cylFourier m f ξ = fourierBesselConst m • ∫ x, cliffordMulC (cylKernelR x ξ) (f x) := by
  simp only [cylFourier, cliffordCoordMul_cylKernel]

theorem fourierBesselConst_pos : 0 < fourierBesselConst m := by
  rw [fourierBesselConst]; exact Real.rpow_pos_of_pos (by positivity) _

/-- `𝓕_cyl[f(−x)](ξ) = 𝓕_cyl[f](−ξ)`. -/
theorem cylFourier_comp_neg (f : E → CliffordCoordVec m) (ξ : E) :
    cylFourier m (fun x => f (-x)) ξ = cylFourier m f (-ξ) := by
  rw [cylFourier_eq, cylFourier_eq]
  congr 1
  rw [← integral_neg_eq_self (fun y => cliffordMulC (cylKernelR y ξ) (f (-y)))]
  simp only [neg_neg, cylKernelR_neg_left]

/-! ## Theorem 2 -/

theorem continuous_cylKernel_left (ξ : E) :
    Continuous fun x : E => cylKernel m (x, ξ) :=
  (hasTemperateGrowth_cylKernel (m := m)).1.continuous.comp
    (Continuous.prodMk continuous_id continuous_const)

theorem aestronglyMeasurable_cylKernel_mul {f : E → CliffordCoordVec m}
    (hf : AEStronglyMeasurable f) (ξ : E) :
    AEStronglyMeasurable (fun x => cliffordMulC (cylKernelR x ξ) (f x)) := by
  have h : (fun x => cliffordMulC (cylKernelR x ξ) (f x)) =
      fun x => cliffordCoordMulL m (cylKernel m (x, ξ)) (f x) := by
    funext x; rw [cliffordCoordMulL_apply, cliffordCoordMul_cylKernel]
  rw [h]
  exact ((cliffordCoordMulL m).continuous₂.comp_aestronglyMeasurable₂
    (continuous_cylKernel_left ξ).aestronglyMeasurable hf)

theorem integrable_cylKernel_mul {f : E → CliffordCoordVec m} (hf : Integrable f) (ξ : E) :
    Integrable (fun x => cliffordMulC (cylKernelR x ξ) (f x)) :=
  hf.norm.mono' (aestronglyMeasurable_cylKernel_mul hf.1 ξ)
    (Eventually.of_forall fun x => by rw [norm_cliffordMulC_cylKernelR])

/-- **`‖𝓕_cyl[f](ξ)‖ ≤ (2π)^{−m/2} ‖f‖₁`**: the kernel acts isometrically. -/
theorem norm_cylFourier_le (f : E → CliffordCoordVec m) (ξ : E) :
    ‖cylFourier m f ξ‖ ≤ fourierBesselConst m * ∫ x, ‖f x‖ := by
  rw [cylFourier_eq, norm_smul, Real.norm_of_nonneg fourierBesselConst_pos.le]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
    fourierBesselConst_pos.le
  congr 1; funext x; rw [norm_cliffordMulC_cylKernelR]

/-- `(2π)^{−m/2} ≤ 2(2/π)^{m/2}`. -/
theorem fourierBesselConst_le : fourierBesselConst m ≤ 2 * (2 / π) ^ ((m : ℝ) / 2) := by
  have hpi := Real.pi_pos
  rw [fourierBesselConst, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  have h1 : (2 * π)⁻¹ ≤ 2 / π := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have := Real.pi_gt_three
    field_simp
    nlinarith
  have h2 : ((2 * π)⁻¹) ^ ((m : ℝ) / 2) ≤ (2 / π) ^ ((m : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : 0 ≤ (2 / π) ^ ((m : ℝ) / 2) := by positivity
  linarith

theorem continuous_cylFourier {f : E → CliffordCoordVec m} (hf : Integrable f) :
    Continuous (cylFourier m f) := by
  have h : cylFourier m f = fun ξ => fourierBesselConst m • ∫ x, cliffordCoordMulL m
      (cylKernel m (x, ξ)) (f x) := rfl
  rw [h]
  refine Continuous.const_smul (c := fourierBesselConst m) (continuous_of_dominated (μ := volume)
    (F := fun (ξ : E) (x : E) => cliffordCoordMulL m (cylKernel m (x, ξ)) (f x))
    (bound := fun x => ‖f x‖) (fun ξ => ?_)
    (fun ξ => Eventually.of_forall fun x => ?_) hf.norm (Eventually.of_forall fun x => ?_))
  · simpa only [cliffordCoordMulL_apply, cliffordCoordMul_cylKernel] using
      aestronglyMeasurable_cylKernel_mul hf.1 ξ
  · rw [cliffordCoordMulL_apply, cliffordCoordMul_cylKernel, norm_cliffordMulC_cylKernelR]
  · exact (cliffordCoordMulL m).continuous₂.comp₂
      ((hasTemperateGrowth_cylKernel (m := m)).1.continuous.comp
        (Continuous.prodMk continuous_const continuous_id)) continuous_const

/-! ## The Riemann–Lebesgue lemma -/

/-- The coefficient `cₐᵦ(z) = (zₐηᵦ − zᵦηₐ)/2` of `z ∧ η` on `eₐ ∧ eᵦ`. -/
def wedgeCoeff (η z : E) (a b : Fin m) : ℝ := (z a * η b - z b * η a) / 2

/-- **Lagrange's identity**: `∑ₐᵦ (zₐηᵦ − zᵦηₐ)² = 2(|z|²|η|² − ⟨z, η⟩²)`. -/
theorem sum_sum_sq_wedge (z η : E) :
    ∑ a, ∑ b, (z a * η b - z b * η a) ^ 2 = 2 * wedgeNormSq z η := by
  have hz : ‖z‖ ^ 2 = ∑ a, z a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hη : ‖η‖ ^ 2 = ∑ a, η a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hi : ⟪z, η⟫ = ∑ a, z a * η a := by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have h : ∀ a b, (z a * η b - z b * η a) ^ 2 =
      z a ^ 2 * η b ^ 2 + z b ^ 2 * η a ^ 2 - 2 * (z a * η a * (z b * η b)) := fun a b => by ring
  have e1 : ∑ a, ∑ b, z a ^ 2 * η b ^ 2 = (∑ a, z a ^ 2) * ∑ b, η b ^ 2 :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have e2 : ∑ a, ∑ b, z b ^ 2 * η a ^ 2 = (∑ a, z a ^ 2) * ∑ b, η b ^ 2 := by
    rw [Finset.sum_comm]; exact e1
  have e3 : ∑ a, ∑ b, 2 * (z a * η a * (z b * η b)) = 2 * (∑ a, z a * η a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2, e3, wedgeNormSq, hz, hη, hi]
  ring

theorem sq_wedgeCoeff_le (η z : E) (a b : Fin m) : wedgeCoeff η z a b ^ 2 ≤ wedgeNormSq z η := by
  have h := sum_sum_sq_wedge z η
  have h1 : (z a * η b - z b * η a) ^ 2 ≤ ∑ a, ∑ b, (z a * η b - z b * η a) ^ 2 :=
    (Finset.single_le_sum (f := fun b => (z a * η b - z b * η a) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (z a * η b - z b * η a) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  have h0 := wedgeNormSq_nonneg z η
  rw [wedgeCoeff, div_pow]
  nlinarith

theorem abs_wedgeCoeff_le (η z : E) (a b : Fin m) : |wedgeCoeff η z a b| ≤ wedgeNorm z η := by
  rw [wedgeNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_wedgeCoeff_le η z a b)

/-- `x ∧ η` in the rotated frame: `Qz ∧ Qη = ∑ₐᵦ cₐᵦ(z) Qeₐ ∧ Qeᵦ`. -/
theorem euclideanWedgeCL_map_eq_sum (Q : E ≃ₗᵢ[ℝ] E) (z η : E) :
    euclideanWedgeCL m (Q z) (Q η) = ∑ a, ∑ b, wedgeCoeff η z a b •
      euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b)) := by
  set W : Fin m → Fin m → CliffordCoordVec m := fun a b =>
    euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b))
  have hW : ∀ a b, W b a = -W a b := fun a b => by
    simp only [W]
    rw [euclideanWedgeCL_apply, euclideanWedgeCL_apply, euclideanWedge_swap, map_neg]
  have h1 : euclideanWedgeCL m (Q z) (Q η) = ∑ a, ∑ b, (z a * η b) • W a b := by
    conv_lhs => rw [← sum_coord_smul_unitVec z, ← sum_coord_smul_unitVec η]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul, W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  have h2 : ∑ a, ∑ b, (z b * η a) • W a b = -∑ a, ∑ b, (z a * η b) • W a b := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hW, smul_neg]
  have h5 : ∀ a b, wedgeCoeff η z a b • W a b =
      (2⁻¹ : ℝ) • ((z a * η b) • W a b) - (2⁻¹ : ℝ) • ((z b * η a) • W a b) := fun a b => by
    rw [wedgeCoeff, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  rw [h1]
  change ∑ a, ∑ b, (z a * η b) • W a b = ∑ a, ∑ b, wedgeCoeff η z a b • W a b
  simp_rw [h5, Finset.sum_sub_distrib, ← Finset.smul_sum, h2]
  module

/-- `cₐᵦ(z)/|z ∧ η|`, bounded by `1`. -/
def wedgeRatio (η z : E) (a b : Fin m) : ℝ := wedgeCoeff η z a b / wedgeNorm z η

theorem abs_wedgeRatio_le_one (η z : E) (a b : Fin m) : |wedgeRatio η z a b| ≤ 1 := by
  rw [wedgeRatio, abs_div, abs_of_nonneg (wedgeNorm_nonneg z η)]
  rcases (wedgeNorm_nonneg z η).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · exact (div_le_one h).2 (abs_wedgeCoeff_le η z a b)

theorem measurable_wedgeRatio (η : E) (a b : Fin m) :
    Measurable fun z : E => wedgeRatio η z a b := by
  unfold wedgeRatio wedgeCoeff wedgeNorm wedgeNormSq
  fun_prop

/-- **The kernel in a rotated frame**: for a linear isometry `Q`, a unit vector `η` and `ρ ∈ ℝ`,
`e^{Qz ∧ ρQη} = cos(ρ|z ∧ η|) + ∑ₐᵦ sin(ρ|z ∧ η|) (cₐᵦ(z)/|z ∧ η|) Qeₐ ∧ Qeᵦ`. -/
theorem cliffordMulC_cylKernelR_map (Q : E ≃ₗᵢ[ℝ] E) {η : E} (hη : ‖η‖ = 1) (ρ : ℝ) (z : E)
    (v : CliffordCoordVec m) :
    cliffordMulC (cylKernelR (Q z) (ρ • Q η)) v =
      ((Real.cos (ρ * wedgeNorm z η) : ℝ) : ℂ) • v + ∑ a, ∑ b,
        ((Real.sin (ρ * wedgeNorm z η) * wedgeRatio η z a b : ℝ) : ℂ) •
          cliffordCoordMul (euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b))) v := by
  have hq : wedgeNormSq (Q z) (ρ • Q η) = (ρ * wedgeNorm z η) ^ 2 := by
    rw [mul_pow, wedgeNorm_sq, wedgeNormSq, wedgeNormSq, norm_smul, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, real_inner_smul_right, LinearIsometryEquiv.inner_map_map, hη,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hw : euclideanWedgeCL m (Q z) (ρ • Q η) = ∑ a, ∑ b, (ρ * wedgeCoeff η z a b) •
      euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b)) := by
    rw [map_smul, euclideanWedgeCL_map_eq_sum, Finset.smul_sum]
    simp only [Finset.smul_sum, smul_smul]
  have hc : ∀ a b, besselProfile (1 / 2) ((ρ * wedgeNorm z η) ^ 2) * (ρ * wedgeCoeff η z a b) =
      Real.sin (ρ * wedgeNorm z η) * wedgeRatio η z a b := fun a b => by
    rw [besselProfile_half_sq_eq_sinc, wedgeRatio]
    rcases (wedgeNorm_nonneg z η).eq_or_lt with h | h
    · have h0 : wedgeCoeff η z a b = 0 := by
        have := abs_wedgeCoeff_le η z a b
        rw [← h] at this
        exact abs_nonpos_iff.1 this
      rw [h0]; simp
    · rcases eq_or_ne ρ 0 with rfl | hρ
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hρ h.ne')]
        field_simp
  rw [← cliffordCoordMul_cliffordC_left,
    show cliffordC m (cylKernelR (Q z) (ρ • Q η)) = cylKernel m (Q z, ρ • Q η) from rfl,
    cylKernel_eq]
  simp only [hq, hw, cliffordCoordMul_add_left, Finset.smul_sum, smul_smul]
  rw [besselProfile_neg_half_sq]
  congr 1
  · rw [← Complex.coe_smul, cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left,
      cliffordMulC_one]
    rfl
  · simp only [cliffordCoordMul_sum_left]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.coe_smul, cliffordCoordMul_smul_left, hc]

/-- The rotation `L_{η + η'} L_η` (a product of two line reflections) carrying `η` to `η'`. -/
def reflPair (η η' : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.reflection (ℝ ∙ η)).trans (Submodule.reflection (ℝ ∙ (η + η')))

theorem reflPair_apply_self {η η' : E} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) :
    reflPair η η' η = η' := by
  simp only [reflPair, LinearIsometryEquiv.trans_apply]
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self η),
    Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  by_cases h0 : η + η' = 0
  · have : η' = -η := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, h0]
    simp [this]
  · have hn : ‖η + η'‖ ^ 2 = 2 * ⟪η + η', η⟫ := by
      rw [@norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, hη, hη',
        real_inner_comm]
      ring
    have hn0 : ‖η + η'‖ ^ 2 ≠ 0 := by positivity
    have : (⟪η + η', η⟫ / ‖η + η'‖ ^ 2) = 2⁻¹ := by
      rw [hn]; field_simp [show ⟪η + η', η⟫ ≠ 0 from fun h => hn0 (by rw [hn, h, mul_zero])]
    rw [this]
    module

/-- `L_{η + ηₖ} L_η → 1` pointwise as `ηₖ → η`, `η ≠ 0`. -/
theorem tendsto_reflPair {η : E} (hη : η ≠ 0) {ηs : ℕ → E} (hηs : Tendsto ηs atTop (𝓝 η))
    (x : E) : Tendsto (fun k => reflPair η (ηs k) x) atTop (𝓝 x) := by
  set y := Submodule.reflection (ℝ ∙ η) x with hy
  have h2 : (2 : ℝ) • η ≠ 0 := smul_ne_zero two_ne_zero hη
  have hform : ∀ w : E, Submodule.reflection (ℝ ∙ w) y = (2 * ⟪w, y⟫ / ‖w‖ ^ 2) • w - y :=
    fun w => by
      rw [Submodule.reflection_singleton_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [mul_div_assoc, ← smul_smul]
      module
  have hcont : ContinuousAt (fun w : E => (2 * ⟪w, y⟫ / ‖w‖ ^ 2) • w - y) ((2 : ℝ) • η) := by
    have : ContinuousAt (fun w : E => 2 * ⟪w, y⟫ / ‖w‖ ^ 2) ((2 : ℝ) • η) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (norm_ne_zero_iff.2 h2))
    exact (this.smul continuousAt_id).sub continuousAt_const
  have h1 : Tendsto (fun k => η + ηs k) atTop (𝓝 ((2 : ℝ) • η)) := by
    have := (tendsto_const_nhds (x := η)).add hηs
    rwa [show η + η = (2 : ℝ) • η by rw [two_smul]] at this
  have h3 := hcont.tendsto.comp h1
  have h4 : (2 * ⟪(2 : ℝ) • η, y⟫ / ‖(2 : ℝ) • η‖ ^ 2) • ((2 : ℝ) • η) - y = x := by
    have hη' : ‖η‖ ≠ 0 := norm_ne_zero_iff.2 hη
    have : (2 * ⟪(2 : ℝ) • η, y⟫ / ‖(2 : ℝ) • η‖ ^ 2) • ((2 : ℝ) • η) =
        (2 * ⟪η, y⟫ / ‖η‖ ^ 2) • η := by
      rw [real_inner_smul_left, norm_smul, smul_smul, Real.norm_two]
      congr 1
      field_simp
    rw [this, ← hform, hy, Submodule.reflection_reflection]
  rw [h4] at h3
  refine h3.congr fun k => ?_
  simp only [Function.comp_apply, reflPair, LinearIsometryEquiv.trans_apply, ← hy, hform]

/-- **The transform in a rotated frame**: `𝓕_cyl[f](ρQη) = (2π)^{−m/2}(∫ cos(ρ|z ∧ η|) f(Qz) dz
+ ∑ₐᵦ (Qeₐ ∧ Qeᵦ) ∫ sin(ρ|z ∧ η|) (cₐᵦ(z)/|z ∧ η|) f(Qz) dz)`. -/
theorem cylFourier_smul_map (Q : E ≃ₗᵢ[ℝ] E) {η : E} (hη : ‖η‖ = 1) (ρ : ℝ)
    {f : E → CliffordCoordVec m} (hf : Integrable f) :
    cylFourier m f (ρ • Q η) = fourierBesselConst m •
      ((∫ z, ((Real.cos (ρ * wedgeNorm z η) : ℝ) : ℂ) • f (Q z)) + ∑ a, ∑ b,
        cliffordCoordMul (euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b)))
          (∫ z, ((Real.sin (ρ * wedgeNorm z η) : ℝ) : ℂ) • ((wedgeRatio η z a b : ℝ) : ℂ) •
            f (Q z))) := by
  rw [cylFourier_eq]
  congr 1
  have hmp := Q.measurePreserving
  rw [← hmp.integral_comp Q.toHomeomorph.measurableEmbedding]
  simp_rw [cliffordMulC_cylKernelR_map Q hη ρ]
  have hfi : Integrable (fun z => f (Q z)) :=
    (hmp.integrable_comp_emb Q.toHomeomorph.measurableEmbedding).2 hf
  have hcos : Integrable (fun z => ((Real.cos (ρ * wedgeNorm z η) : ℝ) : ℂ) • f (Q z)) :=
    hfi.bdd_smul (φ := fun z => ((Real.cos (ρ * wedgeNorm z η) : ℝ) : ℂ)) 1
      (by unfold wedgeNorm wedgeNormSq; fun_prop)
      (Eventually.of_forall fun z => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin : ∀ a b, Integrable (fun z => ((Real.sin (ρ * wedgeNorm z η) : ℝ) : ℂ) •
      ((wedgeRatio η z a b : ℝ) : ℂ) • f (Q z)) := fun a b => by
    refine (hfi.bdd_smul (φ := fun z => ((wedgeRatio η z a b : ℝ) : ℂ)) 1
      (Complex.measurable_ofReal.comp (measurable_wedgeRatio η a b)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)).bdd_smul
      (φ := fun z => ((Real.sin (ρ * wedgeNorm z η) : ℝ) : ℂ)) 1
      (by unfold wedgeNorm wedgeNormSq; fun_prop)
      (Eventually.of_forall fun z => ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_wedgeRatio_le_one η z a b
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have heq : ∀ a b z, ((Real.sin (ρ * wedgeNorm z η) * wedgeRatio η z a b : ℝ) : ℂ) •
      cliffordCoordMul (euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b))) (f (Q z)) =
      cliffordCoordMulL m (euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b)))
        (((Real.sin (ρ * wedgeNorm z η) : ℝ) : ℂ) • ((wedgeRatio η z a b : ℝ) : ℂ) •
          f (Q z)) := fun a b z => by
    simp only [cliffordCoordMulL_apply, map_smul, smul_smul]
    push_cast; ring_nf
  simp_rw [heq]
  have hterm : ∀ a b, Integrable (fun z => cliffordCoordMulL m
      (euclideanWedgeCL m (Q (unitVec a)) (Q (unitVec b)))
        (((Real.sin (ρ * wedgeNorm z η) : ℝ) : ℂ) • ((wedgeRatio η z a b : ℝ) : ℂ) •
          f (Q z))) := fun a b => (ContinuousLinearMap.integrable_comp _ (hsin a b))
  rw [integral_add hcos (integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => hterm a b), integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => hterm a b]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hterm a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(cliffordCoordMulL m _).integral_comp_comm (hsin a b), cliffordCoordMulL_apply]

/-- `Lₖ vₖ → L v` for `Lₖ → L`, `vₖ → v`. -/
theorem tendsto_clm_apply_of_tendsto {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {L : ℕ → F →L[𝕜] G} {L₀ : F →L[𝕜] G} {v : ℕ → F} {v₀ : F}
    (hL : Tendsto L atTop (𝓝 L₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k => L k (v k)) atTop (𝓝 (L₀ v₀)) := by
  have hc : Continuous fun p : (F →L[𝕜] G) × F => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  exact (hc.tendsto (L₀, v₀)).comp (hL.prodMk_nhds hv)

/-- A bounded factor does not spoil the `L¹` convergence `g ∘ Qₖ → g`. -/
theorem tendsto_integral_smul_comp {g : E → CliffordCoordVec m} {c : ℕ → E → ℂ}
    (hc : ∀ k, AEStronglyMeasurable (c k)) (hc1 : ∀ k z, ‖c k z‖ ≤ 1) (hg : Integrable g)
    {Q : ℕ → E ≃ₗᵢ[ℝ] E} (hQ : Tendsto (fun k => ∫ z, ‖g (Q k z) - g z‖) atTop (𝓝 0))
    (h0 : Tendsto (fun k => ∫ z, c k z • g z) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, c k z • g (Q k z)) atTop (𝓝 0) := by
  have hgi : ∀ k, Integrable (fun z => g (Q k z)) := fun k =>
    ((Q k).measurePreserving.integrable_comp_emb (Q k).toHomeomorph.measurableEmbedding).2 hg
  have hbound : ∀ k, ‖(∫ z, c k z • g (Q k z)) - ∫ z, c k z • g z‖ ≤
      ∫ z, ‖g (Q k z) - g z‖ := fun k => by
    have i1 : Integrable (fun z => c k z • g (Q k z)) :=
      (hgi k).bdd_smul 1 (hc k) (Eventually.of_forall (hc1 k))
    have i2 : Integrable (fun z => c k z • g z) :=
      hg.bdd_smul 1 (hc k) (Eventually.of_forall (hc1 k))
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) ((hgi k).sub hg).norm
      (Eventually.of_forall fun z => ?_))
    simp only
    rw [← smul_sub, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1 k z)
  have := squeeze_zero_norm hbound hQ
  simpa using this.add h0

/-- **Theorem 2, the Riemann–Lebesgue part**: for `f ∈ L₁(ℝᵐ)`, `m ≥ 2`, `𝓕_cyl[f](ξ) → 0` as
`|ξ| → ∞`. -/
theorem tendsto_cylFourier_cocompact (hm : 2 ≤ m) {f : E → CliffordCoordVec m}
    (hf : Integrable f) : Tendsto (cylFourier m f) (cocompact E) (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hm0 : 0 < m := by omega
  set u0 : E := unitVec ⟨0, hm0⟩ with hu0
  have hu0n : ‖u0‖ = 1 := by simp [hu0, unitVec]
  set dir : ℕ → E := fun n => if ns n = 0 then u0 else ‖ns n‖⁻¹ • ns n with hdir
  have hdir1 : ∀ n, ‖dir n‖ = 1 := fun n => by
    by_cases h : ns n = 0
    · simp [hdir, h, hu0n]
    · simp only [hdir, h, ite_false, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h)
  obtain ⟨η, hη, φ, hφ, hφη⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := dir) fun n => by rw [mem_sphere_zero_iff_norm]; exact hdir1 n
  rw [mem_sphere_zero_iff_norm] at hη
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  suffices H : Tendsto (fun k => cylFourier m f (ns (φ k))) atTop (𝓝 0) from ⟨φ, H⟩
  set ηs : ℕ → E := fun k => dir (φ k) with hηs
  set ρs : ℕ → ℝ := fun k => ‖ns (φ k)‖ with hρs
  set Q : ℕ → (E ≃ₗᵢ[ℝ] E) := fun k => reflPair η (ηs k) with hQ
  have hnorm : Tendsto ρs atTop atTop :=
    (tendsto_norm_cocompact_atTop.comp hns).comp hφ.tendsto_atTop
  have hρc : Tendsto ρs atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    refine tendsto_comap_iff.2 (hnorm.congr' ?_)
    filter_upwards [hnorm.eventually_ge_atTop 0] with k hk
    simp [Real.norm_eq_abs, abs_of_nonneg hk]
  have hξeq : ∀ᶠ k in atTop, ns (φ k) = ρs k • Q k η := by
    filter_upwards [hnorm.eventually_gt_atTop 0] with k hk
    have hne : ns (φ k) ≠ 0 := norm_pos_iff.1 hk
    rw [hQ, reflPair_apply_self hη (hdir1 (φ k))]
    simp only [hdir, hρs, hne, ite_false, smul_smul]
    rw [mul_inv_cancel₀ hk.ne', one_smul]
  have hQx : ∀ x, Tendsto (fun k => Q k x) atTop (𝓝 x) := fun x =>
    tendsto_reflPair hη0 hφη x
  have hcomp := tendsto_integral_norm_comp_sub (Q₀ := LinearIsometryEquiv.refl ℝ E) hQx hf
  simp only [LinearIsometryEquiv.coe_refl, id_eq] at hcomp
  have hdm : AEStronglyMeasurable fun z : E => wedgeNorm z η := by
    unfold wedgeNorm wedgeNormSq; fun_prop
  -- the cosine part
  have hlim1 : Tendsto (fun k => ∫ z, ((Real.cos (ρs k * wedgeNorm z η) : ℝ) : ℂ) • f (Q k z))
      atTop (𝓝 0) :=
    tendsto_integral_smul_comp (c := fun k z => ((Real.cos (ρs k * wedgeNorm z η) : ℝ) : ℂ))
      (fun k => Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_cos.comp_aestronglyMeasurable (hdm.const_mul _)))
      (fun k z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      hf hcomp ((tendsto_integral_cos_sin_mul_dist_line_smul hm hη hf).1.comp hρc)
  -- the sine parts
  have hlim2 : ∀ a b, Tendsto (fun k => ∫ z, ((Real.sin (ρs k * wedgeNorm z η) : ℝ) : ℂ) •
      ((wedgeRatio η z a b : ℝ) : ℂ) • f (Q k z)) atTop (𝓝 0) := fun a b => by
    have hr : AEStronglyMeasurable fun z : E => ((wedgeRatio η z a b : ℝ) : ℂ) :=
      (Complex.measurable_ofReal.comp (measurable_wedgeRatio η a b)).aestronglyMeasurable
    have hr1 : ∀ z : E, ‖((wedgeRatio η z a b : ℝ) : ℂ)‖ ≤ 1 := fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_wedgeRatio_le_one η z a b
    have hg : Integrable fun z : E => ((wedgeRatio η z a b : ℝ) : ℂ) • f z :=
      hf.bdd_smul 1 hr (Eventually.of_forall hr1)
    have h0 := (tendsto_integral_cos_sin_mul_dist_line_smul hm hη hg).2.comp hρc
    have h1 := tendsto_integral_smul_comp
      (c := fun k z => ((Real.sin (ρs k * wedgeNorm z η) : ℝ) : ℂ) * ((wedgeRatio η z a b : ℝ) : ℂ))
      (fun k => (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_sin.comp_aestronglyMeasurable (hdm.const_mul _))).mul hr)
      (fun k z => by
        rw [norm_mul]
        have hs : ‖((Real.sin (ρs k * wedgeNorm z η) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
        nlinarith [norm_nonneg ((Real.sin (ρs k * wedgeNorm z η) : ℝ) : ℂ), hr1 z,
          norm_nonneg ((wedgeRatio η z a b : ℝ) : ℂ)])
      hf hcomp (h0.congr fun k => by
        simp only [Function.comp_apply, smul_smul]
        rfl)
    simpa only [smul_smul] using h1
  -- assemble
  have hW : ∀ a b, Tendsto (fun k => euclideanWedgeCL m (Q k (unitVec a)) (Q k (unitVec b)))
      atTop (𝓝 (euclideanWedgeCL m (unitVec a) (unitVec b))) := fun a b => by
    have h1 : Tendsto (fun k => euclideanWedgeCL m (Q k (unitVec a))) atTop
        (𝓝 (euclideanWedgeCL m (unitVec a))) :=
      ((euclideanWedgeCL m).continuous.tendsto _).comp (hQx _)
    exact tendsto_clm_apply_of_tendsto h1 (hQx _)
  have hsum : Tendsto (fun k => (∫ z, ((Real.cos (ρs k * wedgeNorm z η) : ℝ) : ℂ) • f (Q k z)) +
      ∑ a, ∑ b, cliffordCoordMul (euclideanWedgeCL m (Q k (unitVec a)) (Q k (unitVec b)))
        (∫ z, ((Real.sin (ρs k * wedgeNorm z η) : ℝ) : ℂ) • ((wedgeRatio η z a b : ℝ) : ℂ) •
          f (Q k z))) atTop (𝓝 0) := by
    have hab : ∀ a b, Tendsto (fun k => cliffordCoordMulL m
        (euclideanWedgeCL m (Q k (unitVec a)) (Q k (unitVec b)))
        (∫ z, ((Real.sin (ρs k * wedgeNorm z η) : ℝ) : ℂ) • ((wedgeRatio η z a b : ℝ) : ℂ) •
          f (Q k z))) atTop (𝓝 0) := fun a b => by
      have h1 := tendsto_clm_apply_of_tendsto
        (((cliffordCoordMulL m).continuous.tendsto _).comp (hW a b)) (hlim2 a b)
      simpa using h1
    have h := hlim1.add (tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ => hab a b)
    simpa [cliffordCoordMulL_apply] using h
  have hfinal := hsum.const_smul (fourierBesselConst m)
  rw [smul_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hξeq] with k hk
  rw [hk, cylFourier_smul_map (Q k) hη (ρs k) hf]

/-- **Theorem 2**: for `f ∈ L₁(ℝᵐ)`, `m ≥ 2`, `𝓕_cyl[f] ∈ L_∞ ∩ C₀(ℝᵐ)` and
`‖𝓕_cyl[f]‖_∞ ≤ 2(2/π)^{m/2} ‖f‖₁`. -/
theorem cylFourier_integrable (hm : 2 ≤ m) {f : E → CliffordCoordVec m} (hf : Integrable f) :
    MemLp (cylFourier m f) ⊤ volume ∧ Continuous (cylFourier m f) ∧
      Tendsto (cylFourier m f) (cocompact E) (𝓝 0) ∧
      ∀ ξ, ‖cylFourier m f ξ‖ ≤ 2 * (2 / π) ^ ((m : ℝ) / 2) * ∫ x, ‖f x‖ := by
  have hb : ∀ ξ, ‖cylFourier m f ξ‖ ≤ 2 * (2 / π) ^ ((m : ℝ) / 2) * ∫ x, ‖f x‖ := fun ξ =>
    (norm_cylFourier_le f ξ).trans (mul_le_mul_of_nonneg_right fourierBesselConst_le
      (integral_nonneg fun _ => norm_nonneg _))
  exact ⟨memLp_top_of_bound (continuous_cylFourier hf).aestronglyMeasurable _
    (Eventually.of_forall hb), continuous_cylFourier hf, tendsto_cylFourier_cocompact hm hf, hb⟩

/-! ## Proposition 2: the differentiation and multiplication rules -/

theorem integrable_cylFourier (f : CliffordSchwartz m) (ξ : E) :
    Integrable (fun x => cliffordCoordMul (cylKernel m (x, ξ)) (f x)) :=
  integrable_kernel (cliffordCoordMulR m) hasTemperateGrowth_cylKernel f ξ

theorem continuous_sinc_wedgeNorm_left (ξ : E) :
    Continuous fun x : E => Real.sinc (wedgeNorm x ξ) := by
  refine Real.continuous_sinc.comp (Real.continuous_sqrt.comp ?_)
  unfold wedgeNormSq; fun_prop

theorem integrable_sinc_wedgeNorm_smul {g : E → CliffordCoordVec m} (hg : Integrable g) (ξ : E) :
    Integrable (fun x => Real.sinc (wedgeNorm x ξ) • g x) :=
  hg.bdd_smul (φ := fun x => Real.sinc (wedgeNorm x ξ)) 1
    (continuous_sinc_wedgeNorm_left ξ).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one _)

theorem besselProfile_half_wedgeNormSq (x ξ : E) :
    besselProfile (1 / 2) (wedgeNormSq x ξ) = Real.sinc (wedgeNorm x ξ) := by
  rw [← wedgeNorm_sq, besselProfile_half_sq_eq_sinc]

/-- **Proposition 2 (i), the differentiation rule**:
`𝓕_cyl[∂f](ξ) = −ξ 𝓕_cyl[f](−ξ) + (2 − m)(2π)^{−m/2} ξ ∫ sinc|x ∧ ξ| f(x) dx`. -/
theorem cylFourier_dirac (f : CliffordSchwartz m) (ξ : E) :
    cylFourier m ((schwartzDiracWeyl m).dirac f) ξ =
      -cliffordMulC (euclideanVec ξ) (cylFourier m f (-ξ)) +
        (((2 : ℝ) - m) * fourierBesselConst m) •
          cliffordMulC (euclideanVec ξ) (∫ x, Real.sinc (wedgeNorm x ξ) • f x) := by
  have hK := hasTemperateGrowth_cylKernel (m := m)
  set e : Fin m → E := fun j => EuclideanSpace.single j (1 : ℝ) with he
  have hdirac : ∀ x, (schwartzDiracWeyl m).dirac f x =
      ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ f x (e j)) := fun x => by
    rw [← toSmoothC_apply, toSmoothC_dirac, smoothDiracWeylC_dirac_apply]
    rfl
  have hj : ∀ j x, cliffordCoordMul (cylKernel m (x, ξ))
      (cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ f x (e j))) =
      cliffordCoordMulR m (kernelMulRight (cylKernel m) (euclideanCliffordGenerator j)
        (x, ξ)) (fderiv ℝ f x (e j)) := fun j x => by
    rw [cliffordCoordMulR_apply, kernelMulRight, cliffordCoordMul_assoc,
      cliffordCoordMul_cliffordC_left]
  have hint : ∀ j, Integrable (fun x => cliffordCoordMulR m (kernelMulRight (cylKernel m)
      (euclideanCliffordGenerator j) (x, ξ)) (fderiv ℝ f x (e j))) := fun j => by
    have := integrable_kernel (cliffordCoordMulR m)
      (hasTemperateGrowth_kernelMulRight hK (euclideanCliffordGenerator j))
      (LineDeriv.lineDerivOp (e j) f) ξ
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using this
  have hibp : ∀ j, ∫ x, cliffordCoordMulR m (kernelMulRight (cylKernel m)
      (euclideanCliffordGenerator j) (x, ξ)) (fderiv ℝ f x (e j)) =
      -∫ x, cliffordCoordMul (cliffordC m (cylKernelDerivR x ξ (e j) 0 *
        euclideanCliffordGenerator j)) (f x) := fun j => by
    rw [kernelIntegral_lineDeriv (cliffordCoordMulR m)
      (hasTemperateGrowth_kernelMulRight hK (euclideanCliffordGenerator j)) f ξ (e j)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [fderiv_kernelMulRight hK, fderiv_cylKernel, cliffordCoordMulR_apply,
      cliffordCoordMul_cliffordC]
  have hint2 : ∀ j, Integrable (fun x => cliffordCoordMul (cliffordC m
      (cylKernelDerivR x ξ (e j) 0 * euclideanCliffordGenerator j)) (f x)) := fun j => by
    have := integrable_kernel (cliffordCoordMulR m) (hasTemperateGrowth_kernelMulRight
      (hasTemperateGrowth_fderiv_apply hK (e j, 0)) (euclideanCliffordGenerator j)) f ξ
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [cliffordCoordMulR_apply, kernelMulRight]
    rw [fderiv_cylKernel, cliffordCoordMul_cliffordC]
  rw [cylFourier, cylFourier]
  simp_rw [hdirac, cliffordCoordMul_sum_right, hj]
  rw [integral_finsetSum _ fun j _ => hint j]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => hint2 j]
  simp_rw [← cliffordCoordMul_sum_left, ← map_sum]
  have hpt : ∀ x, cliffordCoordMul (cliffordC m (∑ j, cylKernelDerivR x ξ (e j) 0 *
      euclideanCliffordGenerator j)) (f x) =
      cliffordMulC (euclideanVec ξ) (cliffordCoordMul (cylKernel m (x, -ξ)) (f x)) +
        ((m : ℝ) - 2) • cliffordMulC (euclideanVec ξ) (Real.sinc (wedgeNorm x ξ) • f x) := by
    intro x
    have hsum := sum_cylKernelDerivR_mul_euclideanVec x ξ
    simp only [euclideanVec_single] at hsum
    rw [hsum, cliffordCoordMul_cliffordC_left, cliffordCoordMul_cylKernel, cliffordMulC_add,
      add_apply, ← cliffordMulC_mul, ContinuousLinearMap.comp_apply,
      cliffordMulC_smul, smul_apply, besselProfile_half_wedgeNormSq]
    simp only [← Complex.coe_smul, map_smul, smul_smul]
    push_cast
    ring_nf
  simp_rw [hpt]
  have hA : Integrable (fun x => cliffordMulC (euclideanVec ξ)
      (cliffordCoordMul (cylKernel m (x, -ξ)) (f x))) :=
    (cliffordMulC (euclideanVec ξ)).integrable_comp (integrable_cylFourier f (-ξ))
  have hB : Integrable (fun x => ((m : ℝ) - 2) • cliffordMulC (euclideanVec ξ)
      (Real.sinc (wedgeNorm x ξ) • f x)) :=
    Integrable.smul ((m : ℝ) - 2) ((cliffordMulC (euclideanVec ξ)).integrable_comp
      (integrable_sinc_wedgeNorm_smul f.integrable ξ))
  rw [integral_add hA hB, integral_smul, (cliffordMulC (euclideanVec ξ)).integral_comp_comm
    (integrable_cylFourier f (-ξ)), (cliffordMulC (euclideanVec ξ)).integral_comp_comm
    (integrable_sinc_wedgeNorm_smul f.integrable ξ), ContinuousLinearMap.map_smul_of_tower]
  rw [smul_neg, smul_add, smul_smul]
  module

theorem contDiff_cylFourier (f : CliffordSchwartz m) : ContDiff ℝ ∞ (cylFourier m f) :=
  (contDiff_kernelIntegral (cliffordCoordMulR m) hasTemperateGrowth_cylKernel f).const_smul _

/-- **The cylindrical Fourier transform on `𝓢(ℝᵐ; ℂ_m)`**, into the smooth functions. -/
def cylFourierC : CliffordSchwartz m →ₗ[ℂ] cliffordSmoothFun m where
  toFun f := ⟨cylFourier m f, mem_cliffordSmoothFun.2 (contDiff_cylFourier f)⟩
  map_add' f g := cliffordSmoothFun.ext fun ξ => by
    change cylFourier m (f + g) ξ = cylFourier m f ξ + cylFourier m g ξ
    rw [cylFourier, cylFourier, cylFourier, ← smul_add, ← integral_add
      (integrable_cylFourier f ξ) (integrable_cylFourier g ξ)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Pi.add_apply, cliffordCoordMul_add_right]
  map_smul' c f := cliffordSmoothFun.ext fun ξ => by
    change cylFourier m (c • f) ξ = c • cylFourier m f ξ
    rw [cylFourier, cylFourier, smul_comm c (fourierBesselConst m), ← integral_smul c]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Pi.smul_apply, cliffordCoordMul_smul_right]

@[simp]
theorem cylFourierC_apply (f : CliffordSchwartz m) (ξ : E) :
    cylFourierC f ξ = cylFourier m f ξ := rfl

theorem fderiv_cylFourier_apply (f : CliffordSchwartz m) (ξ v : E) :
    fderiv ℝ (cylFourier m f) ξ v = fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordC m (cylKernelDerivR x ξ 0 v)) (f x) := by
  have hK := hasTemperateGrowth_cylKernel (m := m)
  have h : cylFourier m f = fourierBesselConst m • kernelIntegral (cliffordCoordMulR m)
      (cylKernel m) f := funext fun ξ => rfl
  rw [h, fderiv_const_smul ((differentiable_kernelIntegral _ hK f) ξ), smul_apply,
    fderiv_kernelIntegral_apply _ hK f]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordCoordMulR_apply]
  rw [fderiv_cylKernel]

/-- **Proposition 2 (ii), the multiplication rule**:
`𝓕_cyl[x f](ξ) = −∂_ξ[𝓕_cyl[f](−ξ)] + (2 − m)(2π)^{−m/2} ∫ sinc|x ∧ ξ| x f(x) dx`. -/
theorem cylFourier_pos (f : CliffordSchwartz m) (ξ : E) :
    cylFourier m ((schwartzDiracWeyl m).pos f) ξ =
      -(smoothDiracWeylC m).dirac (smoothReflectC (cylFourierC f)) ξ +
        (((2 : ℝ) - m) * fourierBesselConst m) •
          ∫ x, Real.sinc (wedgeNorm x ξ) • cliffordMulC (euclideanVec x) (f x) := by
  have hK := hasTemperateGrowth_cylKernel (m := m)
  set e : Fin m → E := fun j => EuclideanSpace.single j (1 : ℝ) with he
  have hpos : ∀ x, (schwartzDiracWeyl m).pos f x =
      cliffordMulC (euclideanVec x) (f x) := fun x => by
    rw [← toSmoothC_apply, toSmoothC_pos, smoothDiracWeylC_pos_apply, sum_smul_cliffordMulC]
    rfl
  have hint : ∀ j, Integrable (fun x => cliffordCoordMul
      (cliffordC m (cylKernelDerivR x (-ξ) 0 (e j))) (f x)) := fun j => by
    refine (integrable_kernel (cliffordCoordMulR m) (hasTemperateGrowth_fderiv_apply hK (0, e j))
      f (-ξ)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [cliffordCoordMulR_apply]
    rw [fderiv_cylKernel]
  rw [smoothDiracWeylC_dirac_apply]
  have hd : ∀ j, fderiv ℝ (fun η => cylFourier m f (-η)) ξ (unitVec j) =
      -fderiv ℝ (cylFourier m f) (-ξ) (e j) := fun j =>
    smoothFun_fderiv_comp_neg_apply (cylFourierC f) ξ (unitVec j)
  have hd' : fderiv ℝ (⇑(smoothReflectC (cylFourierC f))) ξ =
      fderiv ℝ (fun η => cylFourier m f (-η)) ξ := rfl
  rw [hd']
  simp_rw [hd, fderiv_cylFourier_apply, map_neg, Finset.sum_neg_distrib, neg_neg,
    ContinuousLinearMap.map_smul_of_tower, ← Finset.smul_sum]
  simp_rw [← (cliffordMulC _).integral_comp_comm (hint _), ← integral_finsetSum _ fun j _ =>
    ((cliffordMulC (euclideanCliffordGenerator j)).integrable_comp (hint j))]
  have hpt : ∀ x, ∑ j, cliffordMulC (euclideanCliffordGenerator j)
      (cliffordCoordMul (cliffordC m (cylKernelDerivR x (-ξ) 0 (e j))) (f x)) =
      cliffordCoordMul (cylKernel m (x, ξ)) ((schwartzDiracWeyl m).pos f x) +
        ((m : ℝ) - 2) • (Real.sinc (wedgeNorm x ξ) • cliffordMulC (euclideanVec x) (f x)) := by
    intro x
    have hL : ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (cliffordCoordMul (cliffordC m (cylKernelDerivR x (-ξ) 0 (e j))) (f x)) =
        cliffordMulC (∑ j, euclideanCliffordGenerator j * cylKernelDerivR x (-ξ) 0 (e j))
          (f x) := by
      simp_rw [← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_assoc,
        cliffordCoordMul_cliffordC, ← cliffordCoordMul_sum_left, ← map_sum]
    have hsum := sum_euclideanVec_mul_cylKernelDerivR x (-ξ)
    simp only [euclideanVec_single, neg_neg, wedgeNormSq_neg_right] at hsum
    rw [hL, hsum, hpos, cliffordMulC_add, add_apply, ← cliffordMulC_mul,
      ContinuousLinearMap.comp_apply, cliffordMulC_smul, smul_apply,
      cliffordCoordMul_cylKernel, besselProfile_half_wedgeNormSq]
    simp only [← Complex.coe_smul, smul_smul]
    push_cast
    ring_nf
  simp_rw [hpt]
  have hA : Integrable (fun x => cliffordCoordMul (cylKernel m (x, ξ))
      ((schwartzDiracWeyl m).pos f x)) := integrable_cylFourier _ ξ
  have hB : Integrable (fun x => ((m : ℝ) - 2) • (Real.sinc (wedgeNorm x ξ) •
      cliffordMulC (euclideanVec x) (f x))) := by
    have h1 : Integrable (fun x => cliffordMulC (euclideanVec x) (f x)) :=
      (((schwartzDiracWeyl m).pos f).integrable (μ := volume)).congr
        (Eventually.of_forall hpos)
    exact Integrable.smul ((m : ℝ) - 2) (integrable_sinc_wedgeNorm_smul h1 ξ)
  rw [integral_add hA hB, integral_smul, smul_add, cylFourier]
  rw [smul_smul]
  have : ((2 : ℝ) - m) * fourierBesselConst m = -(fourierBesselConst m * ((m : ℝ) - 2)) := by
    ring
  rw [this, neg_smul]
  abel

/-! ## In dimension two -/

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem wedgeNormSq_two_eq_sq (x y : E2) : wedgeNormSq x y = wedge12 x y ^ 2 := by
  rw [wedgeNormSq, wedge12_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct]
  ring

/-- In the plane `e^{x ∧ y} = exp((x₁y₂ − x₂y₁)e₁₂)`. -/
theorem cylKernelR_two (x y : E2) : cylKernelR x y = planeExp (wedge12 x y) := by
  rw [cylKernelR, wedgeNormSq_two_eq_sq, besselProfile_neg_half_sq, besselProfile_half_sq_eq_sinc,
    euclideanWedge, wedge_eq_wedge12_smul, smul_smul, sinc_mul_self, planeExp]

/-- **In dimension two the cylindrical Fourier transform is `𝓕_{𝓗^−}`**:
`𝓕_cyl[f](y) = (1/2π) ∫ exp(−(y ∧ x)) f(x) dx`. -/
theorem cylFourier_two (f : E2 → CliffordCoordVec 2) (y : E2) :
    cylFourier 2 f y = planeCliffordFourier (-1) f y := by
  rw [cylFourier_eq, planeCliffordFourier, fourierBesselConst]
  have hc : (2 * π) ^ (-((2 : ℕ) / 2 : ℝ)) = (2 * π)⁻¹ := by
    norm_num [Real.rpow_neg_one]
  rw [hc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cylKernelR_two, wedge12_swap y x, neg_one_mul]

end CliffordAnalysis
