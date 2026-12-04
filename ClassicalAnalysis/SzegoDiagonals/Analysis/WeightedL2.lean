/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Square-root density isometries of weighted `L²`

For a measurable positive weight `w`, the weighted measure `w μ` and the isometry
`f ↦ √w f` of `L²(w μ; E)` onto `L²(μ; E)`, with its inverse `g ↦ g/√w`, for any real inner
product space `E`.  The isometries of the Clifford-valued boundary and sphere spaces built on it
are `CliffordAnalysis/Hardy/SzegoDiagonals/Analysis/WeightedL2.lean`.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

namespace ClassicalAnalysis.SzegoDiagonals.ExistingWeightedL2

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure α} {w : α → ℝ}

/-- The weighted measure `w μ`. -/
def weightedMeasure (μ : Measure α) (w : α → ℝ) : Measure α :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))

theorem weighted_absolutelyContinuous : weightedMeasure μ w ≪ μ :=
  withDensity_absolutelyContinuous μ _

theorem absolutelyContinuous_weighted (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    μ ≪ weightedMeasure μ w := by
  apply withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
  exact ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne'

omit [MeasurableSpace α] in
theorem norm_sqrt_smul_sq (hp : ∀ x, 0 < w x) (f : α → E) (x : α) :
    ‖Real.sqrt (w x) • f x‖ ^ 2 = w x * ‖f x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hp x).le]

/-- The exact square-integrability equivalence underlying the unitary map. -/
theorem memLp_sqrt_smul_iff (hw : Measurable w) (hp : ∀ x, 0 < w x)
    {f : α → E} (hf : AEStronglyMeasurable f (weightedMeasure μ w)) :
    MemLp (fun x => Real.sqrt (w x) • f x) 2 μ ↔
      MemLp f 2 (weightedMeasure μ w) := by
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (w x) • f x) μ :=
    hw.sqrt.aestronglyMeasurable.smul
    (hf.mono_ac (absolutelyContinuous_weighted hw hp))
  rw [memLp_two_iff_integrable_sq_norm hm,
    memLp_two_iff_integrable_sq_norm hf]
  simp_rw [norm_sqrt_smul_sq hp]
  rw [weightedMeasure, integrable_withDensity_iff_integrable_smul'
    hw.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul]

theorem memLp_sqrt_smul (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 (weightedMeasure μ w)) :
    MemLp (fun x => Real.sqrt (w x) • f x) 2 μ :=
  (memLp_sqrt_smul_iff hw hp (Lp.aestronglyMeasurable f)).mpr (Lp.memLp f)

theorem memLp_inv_sqrt_smul (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 μ) :
    MemLp (fun x => (Real.sqrt (w x))⁻¹ • f x) 2 (weightedMeasure μ w) := by
  have hm : AEStronglyMeasurable (fun x => (Real.sqrt (w x))⁻¹ • f x)
      (weightedMeasure μ w) :=
    (hw.sqrt.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)).mono_ac
      weighted_absolutelyContinuous
  apply (memLp_sqrt_smul_iff hw hp hm).mp
  convert Lp.memLp f using 1
  funext x
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp x)).ne', one_smul]

/-- The map `f ↦ √w f` from `L²(w μ)` to `L²(μ)`. -/
def sqrtDensityToLp (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 (weightedMeasure μ w)) : Lp E 2 μ :=
  (memLp_sqrt_smul hw hp f).toLp (fun x => Real.sqrt (w x) • f x)

/-- The map `f ↦ f / √w` from `L²(μ)` to `L²(w μ)`. -/
def invSqrtDensityToLp (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 μ) : Lp E 2 (weightedMeasure μ w) :=
  (memLp_inv_sqrt_smul hw hp f).toLp (fun x => (Real.sqrt (w x))⁻¹ • f x)

theorem sqrtDensityToLp_ae (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 (weightedMeasure μ w)) :
    sqrtDensityToLp hw hp f =ᵐ[μ] fun x => Real.sqrt (w x) • f x :=
  (memLp_sqrt_smul hw hp f).coeFn_toLp

theorem invSqrtDensityToLp_ae (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 μ) :
    invSqrtDensityToLp hw hp f =ᵐ[weightedMeasure μ w]
      fun x => (Real.sqrt (w x))⁻¹ • f x :=
  (memLp_inv_sqrt_smul hw hp f).coeFn_toLp

theorem inv_sqrtDensityToLp (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 (weightedMeasure μ w)) :
    invSqrtDensityToLp hw hp (sqrtDensityToLp hw hp f) = f := by
  apply Lp.ext
  filter_upwards [invSqrtDensityToLp_ae hw hp (sqrtDensityToLp hw hp f),
    weighted_absolutelyContinuous.ae_eq (sqrtDensityToLp_ae hw hp f)] with x h1 h2
  rw [h1, h2, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp x)).ne', one_smul]

theorem sqrt_invSqrtDensityToLp (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 μ) :
    sqrtDensityToLp hw hp (invSqrtDensityToLp hw hp f) = f := by
  apply Lp.ext
  filter_upwards [sqrtDensityToLp_ae hw hp (invSqrtDensityToLp hw hp f),
    (absolutelyContinuous_weighted hw hp).ae_eq (invSqrtDensityToLp_ae hw hp f)] with x h1 h2
  rw [h1, h2, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp x)).ne', one_smul]

theorem sqrtDensityToLp_add (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f g : Lp E 2 (weightedMeasure μ w)) :
    sqrtDensityToLp hw hp (f + g) = sqrtDensityToLp hw hp f + sqrtDensityToLp hw hp g := by
  apply Lp.ext
  filter_upwards [sqrtDensityToLp_ae hw hp (f + g), sqrtDensityToLp_ae hw hp f,
    sqrtDensityToLp_ae hw hp g,
    Lp.coeFn_add (sqrtDensityToLp hw hp f) (sqrtDensityToLp hw hp g),
    (absolutelyContinuous_weighted hw hp).ae_eq (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]

theorem sqrtDensityToLp_smul (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (c : ℝ) (f : Lp E 2 (weightedMeasure μ w)) :
    sqrtDensityToLp hw hp (c • f) = c • sqrtDensityToLp hw hp f := by
  apply Lp.ext
  filter_upwards [sqrtDensityToLp_ae hw hp (c • f), sqrtDensityToLp_ae hw hp f,
    Lp.coeFn_smul c (sqrtDensityToLp hw hp f),
    (absolutelyContinuous_weighted hw hp).ae_eq (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm]

theorem norm_L2_sq_eq_integral (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_sqrtDensityToLp (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 (weightedMeasure μ w)) : ‖sqrtDensityToLp hw hp f‖ = ‖f‖ := by
  have he : ‖sqrtDensityToLp hw hp f‖ ^ 2 = ‖f‖ ^ 2 := by
    calc
      ‖sqrtDensityToLp hw hp f‖ ^ 2 = ∫ x, w x * ‖f x‖ ^ 2 ∂μ := by
        rw [norm_L2_sq_eq_integral]
        apply integral_congr_ae
        filter_upwards [sqrtDensityToLp_ae hw hp f] with x hx
        rw [hx, norm_sqrt_smul_sq hp]
      _ = ∫ x, ‖f x‖ ^ 2 ∂weightedMeasure μ w := by
        change (∫ x, w x * ‖f x‖ ^ 2 ∂μ) =
          ∫ x, ‖f x‖ ^ 2 ∂μ.withDensity (fun x => ENNReal.ofReal (w x))
        rw [integral_withDensity_eq_integral_toReal_smul
          hw.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul]
      _ = ‖f‖ ^ 2 := (norm_L2_sq_eq_integral f).symm
  nlinarith [norm_nonneg (sqrtDensityToLp hw hp f), norm_nonneg f]

/-- The concrete unitary change of density, with inverse multiplication by
the reciprocal square root. -/
def sqrtDensityL2Equiv (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    Lp E 2 (weightedMeasure μ w) ≃ₗᵢ[ℝ] Lp E 2 μ where
  toFun := sqrtDensityToLp hw hp
  invFun := invSqrtDensityToLp hw hp
  left_inv := inv_sqrtDensityToLp hw hp
  right_inv := sqrt_invSqrtDensityToLp hw hp
  map_add' := sqrtDensityToLp_add hw hp
  map_smul' := sqrtDensityToLp_smul hw hp
  norm_map' := norm_sqrtDensityToLp hw hp

theorem sqrtDensityL2Equiv_ae (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 (weightedMeasure μ w)) :
    sqrtDensityL2Equiv hw hp f =ᵐ[μ] fun x => Real.sqrt (w x) • f x :=
  sqrtDensityToLp_ae hw hp f

theorem sqrtDensityL2Equiv_symm_ae (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (f : Lp E 2 μ) :
    (sqrtDensityL2Equiv hw hp).symm f =ᵐ[weightedMeasure μ w]
      fun x => (Real.sqrt (w x))⁻¹ • f x :=
  invSqrtDensityToLp_ae hw hp f

end ClassicalAnalysis.SzegoDiagonals.ExistingWeightedL2
