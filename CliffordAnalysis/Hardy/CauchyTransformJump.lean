/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.CauchyTransform
public import CliffordAnalysis.Spherical.Polar

/-!
# The jump constant of the Cauchy transform

[BDS82, 27.6–27.7, pp. 211–212]. The constant `c_n = ∫_{ℝⁿ} 2 (1 + |z|²)^{−(n+1)/2} dz` in the jump
of the Cauchy transform across `x₀ = 0` (`Hardy/CauchyTransform.lean`) is the area `ω_{n+1}` of the
unit sphere of `ℝ^{n+1}` (`integral_two_mul_one_add_euclideanSqNorm_rpow`), so with the source's
normalization `T̂ = ω_{n+1}⁻¹ ∫ E(x − u) φ(u) du` the jump is `φ` itself:

`ω_{n+1}⁻¹ (T̂(x₀, x) − T̂(−x₀, x)) → φ(x)`   (`tendsto_inv_smul_cliffordCauchyTransform_sub_neg`),

and weakly `ω_{n+1}⁻¹ ∫ ψ (T̂(x₀, ·) − T̂(−x₀, ·)) → ∫ ψ φ`, the source's
`⟨T, ψ⟩ = lim ∫ ψ(x) (T̂(x + x₀) − T̂(x − x₀)) dx`
(`tendsto_inv_smul_integral_mul_cliffordCauchyTransform_sub_neg`).

## The argument

`(1 + q)^{−a} = Γ(a)⁻¹ ∫₀^∞ t^{a−1} e^{−(1+q)t} dt` (`one_add_rpow_neg_eq_integral`); integrating the
Gaussian `∫ e^{−t|z|²} dz = (π/t)^{n/2}` first (`integral_exp_neg_mul_euclideanSqNorm`), by
Tonelli, leaves `π^{n/2} Γ(a)⁻¹ ∫₀^∞ t^{a − n/2 − 1} e^{−t} dt = π^{n/2} Γ(1/2)/Γ(a)` for
`a = (n + 1)/2`, so
`∫ (1 + |z|²)^{−(n+1)/2} dz = π^{(n+1)/2}/Γ((n+1)/2)` (`integral_one_add_euclideanSqNorm_rpow`),
half the area `2 π^{(n+1)/2}/Γ((n+1)/2)` of `Sⁿ` (`sphereMeasure_real_univ_eq_two_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace CliffordAnalysis

variable {n : ℕ}

/-- The Gaussian on `ℝⁿ`: `∫ exp(−t|z|²) dz = (π/t)^{n/2}`. -/
theorem integral_exp_neg_mul_euclideanSqNorm (t : ℝ) :
    ∫ z : EuclideanPoint n, exp (-(t * euclideanSqNorm z)) = √(π / t) ^ n := by
  have h : ∀ z : EuclideanPoint n, exp (-(t * euclideanSqNorm z)) = ∏ i, exp (-t * z i ^ 2) := by
    intro z
    rw [← exp_sum]
    simp only [euclideanSqNorm, euclideanNormSq, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  simp_rw [h]
  rw [integral_fin_nat_prod_volume_eq_prod (fun _ (x : ℝ) => exp (-t * x ^ 2)), integral_gaussian,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The Gaussian on `ℝⁿ` is integrable. -/
theorem integrable_exp_neg_mul_euclideanSqNorm {t : ℝ} (ht : 0 < t) :
    Integrable fun z : EuclideanPoint n => exp (-(t * euclideanSqNorm z)) := by
  have h : (fun z : EuclideanPoint n => exp (-(t * euclideanSqNorm z))) =
      fun z => ∏ i, exp (-t * z i ^ 2) := by
    funext z
    rw [← exp_sum]
    simp only [euclideanSqNorm, euclideanNormSq, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  rw [h]
  exact Integrable.fintype_prod (f := fun _ (x : ℝ) => exp (-t * x ^ 2)) fun _ =>
    integrable_exp_neg_mul_sq ht

/-- `(1 + q)^{−a} = Γ(a)⁻¹ ∫₀^∞ t^{a−1} e^{−(1+q)t} dt`. -/
theorem one_add_rpow_neg_eq_integral {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    (1 + q) ^ (-a) = (Gamma a)⁻¹ * ∫ t in Ioi 0, t ^ (a - 1) * exp (-((1 + q) * t)) := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha (by linarith), one_div, inv_rpow (by linarith),
    ← rpow_neg (by linarith), mul_comm _ (Gamma a), inv_mul_cancel_left₀ (Gamma_pos_of_pos ha).ne']

/-- `t^{(n+1)/2 − 1} e^{−t} (π/t)^{n/2} = π^{n/2} e^{−t} t^{1/2 − 1}`. -/
theorem rpow_mul_exp_mul_sqrt_div_pow {t : ℝ} (ht : 0 < t) :
    t ^ (((n : ℝ) + 1) / 2 - 1) * exp (-t) * √(π / t) ^ n =
      √π ^ n * (exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) := by
  have hs : √t ^ n = t ^ ((n : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht.le]
    ring_nf
  have hsplit : t ^ (((n : ℝ) + 1) / 2 - 1) = t ^ ((n : ℝ) / 2) * t ^ ((1 / 2 : ℝ) - 1) := by
    rw [← rpow_add ht]
    ring_nf
  have hpos : 0 < t ^ ((n : ℝ) / 2) := rpow_pos_of_pos ht _
  rw [sqrt_div' π ht.le, div_pow, hs, hsplit]
  field_simp

/-- **`∫_{ℝⁿ} (1 + |z|²)^{−(n+1)/2} dz = π^{(n+1)/2} / Γ((n+1)/2)`**, by writing the power as a
Gamma integral and integrating the Gaussian first. -/
theorem integral_one_add_euclideanSqNorm_rpow :
    ∫ z : EuclideanPoint n, (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2) =
      √π ^ (n + 1) / Gamma (((n : ℝ) + 1) / 2) := by
  set a : ℝ := ((n : ℝ) + 1) / 2 with ha_def
  have ha : 0 < a := by positivity
  set F : ℝ → EuclideanPoint n → ℝ := fun t z =>
    t ^ (a - 1) * exp (-((1 + euclideanSqNorm z) * t))
  have hF : ∀ t z, F t z = t ^ (a - 1) * exp (-t) * exp (-(t * euclideanSqNorm z)) := by
    intro t z
    simp only [F, mul_assoc, ← exp_add]
    congr 2
    ring
  have hrep : ∀ z : EuclideanPoint n, (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2) =
      (Gamma a)⁻¹ * ∫ t in Ioi 0, F t z := fun z => by
    rw [show -((n : ℝ) + 1) / 2 = -a by rw [ha_def]; ring]
    exact one_add_rpow_neg_eq_integral ha (euclideanSqNorm_nonneg z)
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫ z, F t z = √π ^ n * (exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) := by
    intro t ht
    simp_rw [hF]
    rw [integral_const_mul, integral_exp_neg_mul_euclideanSqNorm t]
    exact rpow_mul_exp_mul_sqrt_div_pow ht
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [Function.uncurry_def, F, euclideanSqNorm, euclideanNormSq]
    fun_prop
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp_rw [Function.uncurry_apply_pair, hF]
      exact (integrable_exp_neg_mul_euclideanSqNorm ht).const_mul _
    · have hg : IntegrableOn (fun t : ℝ => √π ^ n * (exp (-t) * t ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
        (GammaIntegral_convergent one_half_pos).const_mul _
      refine IntegrableOn.congr_fun hg (fun t ht => ?_) measurableSet_Ioi
      simp only [Function.uncurry_apply_pair]
      rw [← hinner t ht]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [Real.norm_eq_abs, abs_of_nonneg]
      simp only [F]
      exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le
  simp_rw [hrep]
  rw [integral_const_mul, ← integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi
    hinner, integral_const_mul, ← Gamma_eq_integral one_half_pos, Gamma_one_half_eq, pow_succ]
  field_simp

/-- **The jump constant is the area of `Sⁿ`** [BDS82, 27.7, p. 212]:
`∫_{ℝⁿ} 2 (1 + |z|²)^{−(n+1)/2} dz = ω_{n+1}`, the area of the unit sphere of `ℝ^{n+1}`. -/
theorem integral_two_mul_one_add_euclideanSqNorm_rpow :
    ∫ z : EuclideanPoint n, 2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2) =
      (sphereMeasure (n + 1)).real univ := by
  rw [integral_const_mul, integral_one_add_euclideanSqNorm_rpow,
    sphereMeasure_real_univ_eq_two_mul]
  push_cast
  ring

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The Plemelj–Sokhotski jump, normalized** [BDS82, 27.7, p. 212]: for `φ` continuous with
compact support, `ω_{n+1}⁻¹ (T̂(x₀, x) − T̂(−x₀, x)) → φ(x)` as `x₀ → 0+`, `ω_{n+1}` the area of the
unit sphere of `ℝ^{n+1}`. -/
theorem tendsto_inv_smul_cliffordCauchyTransform_sub_neg
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (x : EuclideanPoint n) :
    Tendsto (fun x₀ : ℝ => ((sphereMeasure (n + 1)).real univ)⁻¹ •
        (𝔈 (cliffordCauchyTransform u (x₀, x)) - 𝔈 (cliffordCauchyTransform u (-x₀, x))))
      (𝓝[>] 0) (𝓝 (u x)) := by
  have h := (tendsto_cliffordCauchyTransform_sub_neg hu huc x).const_smul
    ((sphereMeasure (n + 1)).real univ)⁻¹
  rwa [integral_two_mul_one_add_euclideanSqNorm_rpow, smul_smul,
    inv_mul_cancel₀ (sphereMeasure_real_univ_pos n.succ_pos).ne', one_smul] at h

/-- **The jump, weakly and normalized** [BDS82, 27.7, p. 212]: for `ψ` integrable,
`ω_{n+1}⁻¹ ∫ ψ(x) (T̂(x₀, x) − T̂(−x₀, x)) dx → ∫ ψ φ` as `x₀ → 0+`. -/
theorem tendsto_inv_smul_integral_mul_cliffordCauchyTransform_sub_neg
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {ψ : EuclideanPoint n → ℝ} (hψ : Integrable ψ) :
    Tendsto (fun x₀ : ℝ => ((sphereMeasure (n + 1)).real univ)⁻¹ •
        ∫ x, ψ x • (𝔈 (cliffordCauchyTransform u (x₀, x)) -
          𝔈 (cliffordCauchyTransform u (-x₀, x)))) (𝓝[>] 0) (𝓝 (∫ x, ψ x • u x)) := by
  have h := (tendsto_integral_mul_cliffordCauchyTransform_sub_neg hu huc hψ).const_smul
    ((sphereMeasure (n + 1)).real univ)⁻¹
  rwa [integral_two_mul_one_add_euclideanSqNorm_rpow, smul_smul,
    inv_mul_cancel₀ (sphereMeasure_real_univ_pos n.succ_pos).ne', one_smul] at h

end CliffordAnalysis
