/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.PoissonConeLimit
public import ClassicalAnalysis.Lp.WeakLpLimit
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Monogenic functions with bounded `Lᵖ` means, `1 < p < ∞`

[BVA89, Theorem 3.4] for `1 < p < ∞`, `m = n + 1 ≥ 2`: a left monogenic `f` in the unit ball has
`sup_{r<1} ∫ |f(rξ)|ᵖ dσ(ξ) < ∞` iff `f = ω⁻¹ P[F]` for some `F ∈ L_p⁺`
(`bounded_means_iff_poisson`).

## The argument

The paper's. The slices `f(r ·)` are in `L⁺` with Poisson integral `ω f(r ·)`
(`isBallHardyPlus_slice_and_ballPoissonIntegral`): the flux through the sphere of radius `r` is the
Cauchy integral of the slice, `E` being homogeneous of degree `−n`
(`ballFluxMul_zero_eq_ballCauchyIntegral`), so Cauchy's formula and theorem on that sphere give
`C[f(r ·)] = ω f(r ·)` inside the unit ball and `0` outside (`ballCauchyIntegral_slice`). Bounded in
`Lᵖ`, the slices have a weak limit `F` along an ultrafilter finer than `r → 1⁻`
(`ClassicalAnalysis.exists_ultrafilter_tendsto_integral_mul`); in coordinates the Poisson and Cauchy
integrals are integrals against continuous kernels (`ballPoissonIntegral_apply`,
`ballCauchyIntegral_apply`), so `ω f(x) = P[F](x)` and `C[F] = 0` outside the ball pass to the limit
(`isBallHardyPlus_and_eq_of_tendsto`, for any weak limit in `L¹`;
`exists_isBallHardyPlus_of_bounded_means`). Conversely, Hölder's inequality with the Poisson kernel
(`enorm_poisson_rpow_le`), Tonelli and `P(rξ, η) = P(rη, ξ)` bound the means by `∫ |F|ᵖ`
(`integral_slice_rpow_le`, [BVA89, Lemma 3.3]), also for `p = 1`. For `p = 1` the paper's weak
compactness of the unit ball of `L₁` fails; `Hardy/PoissonBoundedMeansL1.lean` proves that case.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv

variable {n : ℕ}

/-- `E(z) = −ω⁻¹ |z|^{−(n+1)} z`. -/
theorem fundamentalSolution_eq_smul_ι (z : EuclideanPoint (n + 1)) :
    fundamentalSolution (n + 1) z =
      (-((sphereMeasure (n + 1)).real univ)⁻¹ * (euclideanNorm z ^ (n + 1))⁻¹) •
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) z := by
  have hz0 := euclideanNorm_nonneg z
  rw [fundamentalSolution, cauchyKernel_eq_smul_ι, ← sq_euclideanNorm,
    ← Real.rpow_natCast (euclideanNorm z) 2, ← Real.rpow_mul hz0,
    ← Real.rpow_natCast (euclideanNorm z) (n + 1), ← Real.rpow_neg hz0, smul_smul]
  congr 3
  push_cast
  ring

/-- **The flux through the sphere of radius `r` is the Cauchy integral of the slice**:
`∫_{|y|=r} E(y − rx) dσ_y f(y) = ω⁻¹ C[f(r ·)](x)`, `E` homogeneous of degree `−n`. -/
theorem ballFluxMul_zero_eq_ballCauchyIntegral {r : ℝ} (hr : 0 < r)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (x : EuclideanPoint (n + 1)) :
    ballFluxMul 0 r (fun y => fundamentalSolution (n + 1) (y - r • x)) f =
      ((sphereMeasure (n + 1)).real univ)⁻¹ •
        ballCauchyIntegral (fun u => f (r • 𝔢 (n + 1) u)) x := by
  rw [ballCauchyIntegral, ballFluxMul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [zero_add, cliffordCoordinates_apply]
  rw [show r • 𝔢 (n + 1) u - r • x = r • (𝔢 (n + 1) u - x) by rw [smul_sub],
    fundamentalSolution_eq_smul_ι, euclideanNorm_smul, abs_of_pos hr, map_smul, smul_mul_assoc,
    smul_mul_assoc, map_smul, smul_smul, smul_smul,
    show 𝔢 (n + 1) u - x = -(x - 𝔢 (n + 1) u) by abel, map_neg]
  have e1 : ∀ A B C : EuclideanCliffordAlgebra (n + 1), (r • -A) * B * C = (-r) • (A * B * C) :=
    fun A B C => by simp only [smul_neg, neg_mul, smul_mul_assoc, neg_smul, mul_assoc]
  rw [e1, map_smul, smul_smul]
  congr 1
  rw [mul_pow, mul_inv]
  field_simp
  ring

theorem euclideanNormSq_lt_one_iff {x : EuclideanPoint (n + 1)} :
    euclideanNormSq x < 1 ↔ euclideanNorm x < 1 := by
  rw [← sq_euclideanNorm, sq_lt_one_iff₀ (euclideanNorm_nonneg x)]

theorem isOpen_unitBall : IsOpen {x : EuclideanPoint (n + 1) | euclideanNormSq x < 1} :=
  isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const

/-- **The slices of a monogenic function in the unit ball are Cauchy integrals**:
`C[f(r ·)](x) = ω f(rx)` for `|x| < 1`, and `0` for `|x| > 1`, `0 < r < 1`. -/
theorem ballCauchyIntegral_slice {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (x : EuclideanPoint (n + 1)) :
    (euclideanNormSq x < 1 → ballCauchyIntegral (fun u => f (r • 𝔢 (n + 1) u)) x =
      (sphereMeasure (n + 1)).real univ • 𝔈 (n + 1) (f (r • x))) ∧
    (1 < euclideanNormSq x → ballCauchyIntegral (fun u => f (r • 𝔢 (n + 1) u)) x = 0) := by
  have hω : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf
  have hsub : euclideanClosedBall (0 : EuclideanPoint (n + 1)) r ⊆
      {x | euclideanNormSq x < 1} := fun y hy => by
    have : euclideanNorm y ≤ r := by simpa [euclideanClosedBall] using hy
    exact euclideanNormSq_lt_one_iff.2 (by linarith)
  have hflux := ballFluxMul_zero_eq_ballCauchyIntegral hr0 f x
  have hnorm : euclideanNorm (r • x - 0) = r * euclideanNorm x := by
    rw [sub_zero, euclideanNorm_smul, abs_of_pos hr0]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hin : r • x ∈ euclideanBall (0 : EuclideanPoint (n + 1)) r := by
      show euclideanNorm (r • x - 0) < r
      rw [hnorm]
      have := euclideanNormSq_lt_one_iff.1 hx
      nlinarith
    have h := ballFluxMul_fundamentalSolution_sub hin isOpen_unitBall hsub
      (hsm.cliffordContDiffOn 1) hD
    rw [hflux, cliffordCoordinates_apply] at h
    rw [← h, smul_smul, mul_inv_cancel₀ hω, one_smul]
  · have hout : r • x ∉ euclideanClosedBall (0 : EuclideanPoint (n + 1)) r := by
      intro hm
      have h1 : euclideanNorm (r • x - 0) ≤ r := hm
      rw [hnorm] at h1
      have h2 : 1 < euclideanNorm x := by
        by_contra h3
        push Not at h3
        have := (euclideanNormSq_lt_one_iff (x := x)).not.1 (by linarith)
        linarith [sq_euclideanNorm x, euclideanNorm_nonneg x,
          show euclideanNorm x ^ 2 ≤ 1 by nlinarith [euclideanNorm_nonneg x]]
      nlinarith
    have h := ballFluxMul_fundamentalSolution_sub_of_notMem hr0 hout isOpen_unitBall hsub
      (hsm.cliffordContDiffOn 1)
    rw [setIntegral_congr_fun (measurableSet_euclideanBall 0 r) (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply,
        hD (hsub (euclideanBall_subset_euclideanClosedBall 0 r hy))]] at h
    simp only [integral_zero, sub_zero] at h
    rw [hflux] at h
    exact (smul_eq_zero.1 h).resolve_left (inv_ne_zero hω)

theorem continuous_slice {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun u : unitSphere (n + 1) => 𝔈 (n + 1) (f (r • 𝔢 (n + 1) u)) := by
  obtain ⟨hsm, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf
  refine hsm.continuousOn.comp_continuous (by fun_prop) fun u => ?_
  show euclideanNormSq (r • 𝔢 (n + 1) u) < 1
  rw [euclideanNormSq_lt_one_iff, euclideanNorm_smul_euclideanSpaceEquiv hr0]
  exact hr1

/-- **The slices are in `L⁺` with Poisson integral `ω f(r ·)`**, `0 < r < 1`. -/
theorem isBallHardyPlus_slice_and_ballPoissonIntegral
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsBallHardyPlus (fun u => f (r • 𝔢 (n + 1) u)) ∧ ∀ x, euclideanNormSq x < 1 →
      ballPoissonIntegral (fun u => f (r • 𝔢 (n + 1) u)) x =
        (sphereMeasure (n + 1)).real univ • 𝔈 (n + 1) (f (r • x)) := by
  have hF : IsBallHardyPlus (fun u => f (r • 𝔢 (n + 1) u)) :=
    ⟨(continuous_slice hf hr0.le hr1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),
      fun z hz => (ballCauchyIntegral_slice hf hr0 hr1 z).2 hz⟩
  exact ⟨hF, fun x hx => (ballPoissonIntegral_eq_ballCauchyIntegral hF hx).trans
    ((ballCauchyIntegral_slice hf hr0 hr1 x).1 hx)⟩

/-! ## Coordinates of the Poisson and Cauchy integrals -/

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

theorem euclideanNorm_sub_ne_zero {z : EuclideanPoint (n + 1)} (hz : euclideanNormSq z ≠ 1)
    (u : unitSphere (n + 1)) : euclideanNorm (𝔢 (n + 1) u - z) ≠ 0 := fun h => by
  rw [← norm_euclideanSpaceEquiv_symm, norm_eq_zero, map_sub, sub_eq_zero] at h
  have h' : 𝔢 (n + 1) u = z := by
    have := congrArg (𝔢 (n + 1)) h
    simpa using this
  exact hz (h' ▸ euclideanNormSq_euclideanSpaceEquiv u)

theorem continuous_sphere_coe :
    Continuous fun u : unitSphere (n + 1) => 𝔢 (n + 1) (u : EuclideanSpace ℝ (Fin (n + 1))) :=
  (𝔢 (n + 1)).continuous.comp continuous_subtype_val

/-- The Poisson kernel `u ↦ (1 − |x|²)/|x − u|^{n+1}` as a bounded continuous function,
`|x| < 1`. -/
def poissonBCF {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1) :
    unitSphere (n + 1) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u => (1 - euclideanNormSq x) /
      euclideanNorm (x - 𝔢 (n + 1) u) ^ (n + 1), by
    refine continuous_const.div ((continuous_euclideanNorm.comp
      (continuous_const.sub continuous_sphere_coe)).pow _) fun u => pow_ne_zero _ ?_
    rw [euclideanNorm_sub_comm]
    exact euclideanNorm_sub_ne_zero hx.ne u⟩

theorem poissonBCF_apply {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1)
    (u : unitSphere (n + 1)) :
    poissonBCF hx u = (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) u) ^ (n + 1) := rfl

/-- **The coordinates of the Poisson integral**. -/
theorem ballPoissonIntegral_apply {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1)
    {G : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : Integrable (fun u => 𝔈 (n + 1) (G u)) (sphereMeasure (n + 1)))
    (k : Finset (Fin (n + 1))) :
    ballPoissonIntegral G x k =
      ∫ u, poissonBCF hx u * 𝔈 (n + 1) (G u) k ∂sphereMeasure (n + 1) := by
  have hi : Integrable (fun u => poissonBCF hx u • 𝔈 (n + 1) (G u)) (sphereMeasure (n + 1)) :=
    hG.bdd_smul ‖poissonBCF hx‖ (poissonBCF hx).continuous.aestronglyMeasurable
      (Eventually.of_forall fun u => (poissonBCF hx).norm_coe_le_norm u)
  rw [ballPoissonIntegral]
  exact eval_integral (integrable_pi_iff.1 hi) k

/-- The coefficients of the Cauchy integral in coordinates, `|z| ≠ 1`. -/
def cauchyBCF {z : EuclideanPoint (n + 1)} (hz : euclideanNormSq z ≠ 1)
    (j k : Finset (Fin (n + 1))) : unitSphere (n + 1) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u => (euclideanNorm (𝔢 (n + 1) u - z) ^ (n + 1))⁻¹ *
      cliffordMulCoord (n + 1) (𝔈 (n + 1) (ιₙ (z - 𝔢 (n + 1) u) * ιₙ (𝔢 (n + 1) u)))
        (fun i => if k = i then 1 else 0) j, by
    set L : EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
      LinearMap.toContinuousLinearMap ((𝔈 (n + 1)).toLinearMap ∘ₗ ιₙ)
    have hA : Continuous fun u : unitSphere (n + 1) =>
        𝔈 (n + 1) (ιₙ (z - 𝔢 (n + 1) u) * ιₙ (𝔢 (n + 1) u)) :=
      ((cliffordMulCoord (n + 1)).continuous₂.comp₂ (L.continuous.comp
        ((continuous_const (y := z)).sub continuous_sphere_coe))
        (L.continuous.comp continuous_sphere_coe)).congr fun u => by
          simp only [Function.uncurry_apply_pair, L, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Pi.sub_apply]
          exact cliffordMulCoord_apply _ _
    refine (((continuous_euclideanNorm.comp (continuous_sphere_coe.sub continuous_const)).pow _
      |>.inv₀ fun u => pow_ne_zero _ (euclideanNorm_sub_ne_zero hz u))).mul ?_
    exact (continuous_apply j).comp (((cliffordMulCoord (n + 1)).continuous.comp hA).clm_apply
      continuous_const)⟩

theorem cauchyBCF_apply {z : EuclideanPoint (n + 1)} (hz : euclideanNormSq z ≠ 1)
    (j k : Finset (Fin (n + 1))) (u : unitSphere (n + 1)) :
    cauchyBCF hz j k u = (euclideanNorm (𝔢 (n + 1) u - z) ^ (n + 1))⁻¹ *
      cliffordMulCoord (n + 1) (𝔈 (n + 1) (ιₙ (z - 𝔢 (n + 1) u) * ιₙ (𝔢 (n + 1) u)))
        (fun i => if k = i then 1 else 0) j := rfl

/-- **The coordinates of the Cauchy integral**: `C[G](z)_j = ∑_k ∫ c_{jk} G_k`, `|z| ≠ 1`. -/
theorem ballCauchyIntegral_apply {z : EuclideanPoint (n + 1)} (hz : euclideanNormSq z ≠ 1)
    {G : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : Integrable (fun u => 𝔈 (n + 1) (G u)) (sphereMeasure (n + 1)))
    (j : Finset (Fin (n + 1))) :
    ballCauchyIntegral G z j =
      ∑ k, ∫ u, cauchyBCF hz j k u * 𝔈 (n + 1) (G u) k ∂sphereMeasure (n + 1) := by
  have hi := integrable_ballCauchyIntegrand hG hz
  rw [ballCauchyIntegral, eval_integral (integrable_pi_iff.1 hi), ← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have e : 𝔈 (n + 1) (ιₙ (z - 𝔢 (n + 1) u) * ιₙ (𝔢 (n + 1) u) * G u) =
        cliffordMulCoord (n + 1) (𝔈 (n + 1) (ιₙ (z - 𝔢 (n + 1) u) * ιₙ (𝔢 (n + 1) u)))
          (𝔈 (n + 1) (G u)) := (cliffordMulCoord_apply _ _).symm
    simp only [Pi.smul_apply, smul_eq_mul, e]
    have hsum := LinearMap.pi_apply_eq_sum_univ (cliffordMulCoord (n + 1)
      (𝔈 (n + 1) (ιₙ (z - 𝔢 (n + 1) u) * ιₙ (𝔢 (n + 1) u)))).toLinearMap (𝔈 (n + 1) (G u))
    erw [hsum]
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, cauchyBCF_apply, ContinuousLinearMap.coe_coe]
    ring
  · intro k _
    exact (integrable_pi_iff.1 hG k).bdd_mul (c := ‖cauchyBCF hz j k‖)
      (cauchyBCF hz j k).continuous.aestronglyMeasurable
      (Eventually.of_forall fun u => (cauchyBCF hz j k).norm_coe_le_norm u)

/-! ## Bounded `Lᵖ` means give a Poisson integral, `p > 1` -/

/-- The `Lᵖ` bound of a component of the slices from the bound of their means. -/
theorem eLpNorm_slice_apply_le {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {p : ℝ} (hp : 0 < p) {M : ℝ}
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hM : ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p ∂sphereMeasure (n + 1) ≤ M)
    (k : Finset (Fin (n + 1))) :
    eLpNorm (fun u : unitSphere (n + 1) => 𝔈 (n + 1) (f (r • 𝔢 (n + 1) u)) k) (ENNReal.ofReal p)
      (sphereMeasure (n + 1)) ≤ ENNReal.ofReal (max M 0) ^ (1 / p) := by
  have hc := continuous_slice hf hr0 hr1
  refine (eLpNorm_mono ((continuous_apply k).comp hc).aestronglyMeasurable
    (g := fun u : unitSphere (n + 1) => 𝔈 (n + 1) (f (r • 𝔢 (n + 1) u)))
    fun u => ?_).trans ?_
  · exact norm_le_pi_norm (𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))) k
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hc.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  gcongr
  have hi : Integrable (fun u : unitSphere (n + 1) => ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p)
      (sphereMeasure (n + 1)) :=
    (hc.norm.rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫⁻ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ₑ ^ p ∂sphereMeasure (n + 1)
      = ∫⁻ u, ENNReal.ofReal (‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p) ∂sphereMeasure (n + 1) :=
        lintegral_congr fun u => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    _ = ENNReal.ofReal (∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p ∂sphereMeasure (n + 1)) :=
        (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (max M 0) := ENNReal.ofReal_le_ofReal (hM.trans (le_max_left _ _))

/-- The coordinates of the slices `f(r ·)`, `0 < r < 1`, and `0` for other `r`. -/
def ballSliceCoord (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (r : ℝ)
    (k : Finset (Fin (n + 1))) (u : unitSphere (n + 1)) : ℝ :=
  if r ∈ Ioo (0 : ℝ) 1 then 𝔈 (n + 1) (f (r • 𝔢 (n + 1) u)) k else 0

theorem ballSliceCoord_of_mem {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (k : Finset (Fin (n + 1))) (u : unitSphere (n + 1)) :
    ballSliceCoord f r k u = 𝔈 (n + 1) (f (r • 𝔢 (n + 1) u)) k := by
  rw [ballSliceCoord, ite_eq_left_of_eq_true _ _ (eq_true hr)]

theorem measurable_ballSliceCoord {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) (r : ℝ) (k : Finset (Fin (n + 1))) :
    Measurable (ballSliceCoord f r k) := by
  unfold ballSliceCoord; split_ifs with hr
  · exact ((continuous_apply k).comp (continuous_slice hf hr.1.le hr.2)).measurable
  · exact measurable_const

/-- **Weak limits of the slices**: if the coordinates of the slices `f(r ·)` converge against
bounded continuous functions to integrable `h_k` along an ultrafilter finer than `r → 1⁻`, then
`F = ∑ h_k e_k` is in `L⁺` and `f = ω⁻¹ P[F]` in the ball: the Poisson integrals `ω f(r ·)` of the
slices and their Cauchy integrals, zero outside the ball, pass to the limit against continuous
kernels. -/
theorem isBallHardyPlus_and_eq_of_tendsto
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {U : Ultrafilter ℝ}
    (hUl : (U : Filter ℝ) ≤ 𝓝[<] (1 : ℝ)) {h : Finset (Fin (n + 1)) → unitSphere (n + 1) → ℝ}
    (hhi : ∀ k, Integrable (h k) (sphereMeasure (n + 1)))
    (hlim : ∀ k (ψ : unitSphere (n + 1) →ᵇ ℝ), Tendsto
      (fun r => ∫ u, ψ u * ballSliceCoord f r k u ∂sphereMeasure (n + 1)) U
      (𝓝 (∫ u, ψ u * h k u ∂sphereMeasure (n + 1)))) :
    IsBallHardyPlus (fun u => (𝔈 (n + 1)).symm fun k => h k u) ∧
      ∀ x, euclideanNormSq x < 1 → 𝔈 (n + 1) (f x) =
        ((sphereMeasure (n + 1)).real univ)⁻¹ •
          ballPoissonIntegral (fun u => (𝔈 (n + 1)).symm fun k => h k u) x := by
  classical
  have hω : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  set σ := sphereMeasure (n + 1)
  set g := ballSliceCoord f
  set F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun u =>
    (𝔈 (n + 1)).symm fun k => h k u
  have hF : ∀ u, 𝔈 (n + 1) (F u) = fun k => h k u := fun u => by simp [F]
  have hFi : Integrable (fun u => 𝔈 (n + 1) (F u)) σ := by
    simp only [hF]; exact integrable_pi_iff.2 hhi
  have hev : ∀ᶠ r in (U : Filter ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    hUl (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
  have hgr : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ k u, g r k u = 𝔈 (n + 1) (f (r • 𝔢 (n + 1) u)) k :=
    fun r hr k u => ballSliceCoord_of_mem hr k u
  -- the Poisson representation
  have hpois : ∀ x, euclideanNormSq x < 1 →
      (sphereMeasure (n + 1)).real univ • 𝔈 (n + 1) (f x) = ballPoissonIntegral F x := by
    intro x hx
    funext k
    rw [ballPoissonIntegral_apply hx hFi k]
    simp only [hF]
    have h1 : Tendsto (fun r => (sphereMeasure (n + 1)).real univ * 𝔈 (n + 1) (f (r • x)) k)
        (U : Filter ℝ)
        (𝓝 (∫ u, poissonBCF hx u * h k u ∂σ)) := by
      refine (hlim k (poissonBCF hx)).congr' ?_
      filter_upwards [hev] with r hr
      have := (isBallHardyPlus_slice_and_ballPoissonIntegral hf hr.1 hr.2).2 x hx
      have h2 := congrFun this k
      rw [ballPoissonIntegral_apply hx
        (isBallHardyPlus_slice_and_ballPoissonIntegral hf hr.1 hr.2).1.1 k] at h2
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [← h2]
      exact integral_congr_ae (Eventually.of_forall fun u => by simp only [hgr r hr])
    have h3 : Tendsto (fun r => (sphereMeasure (n + 1)).real univ * 𝔈 (n + 1) (f (r • x)) k)
        (U : Filter ℝ)
        (𝓝 ((sphereMeasure (n + 1)).real univ * 𝔈 (n + 1) (f x) k)) := by
      obtain ⟨hsm, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf
      have hca : ContinuousAt (fun y => 𝔈 (n + 1) (f y) k) x :=
        (continuous_apply k).continuousAt.comp
          ((hsm.continuousOn.continuousAt (isOpen_unitBall.mem_nhds hx)))
      have hr : Tendsto (fun r : ℝ => r • x) (U : Filter ℝ) (𝓝 x) := by
        have : Tendsto (fun r : ℝ => r • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at this
        exact this.mono_left (hUl.trans nhdsWithin_le_nhds)
      exact (hca.tendsto.comp hr).const_mul _
    exact tendsto_nhds_unique h3 h1
  refine ⟨⟨hFi, fun z hz => ?_⟩, fun x hx => ?_⟩
  · funext j
    rw [ballCauchyIntegral_apply hz.ne' hFi j]
    simp only [hF, Pi.zero_apply]
    have h1 : Tendsto (fun r => ∑ k, ∫ u, cauchyBCF hz.ne' j k u * g r k u ∂σ) (U : Filter ℝ)
        (𝓝 (∑ k, ∫ u, cauchyBCF hz.ne' j k u * h k u ∂σ)) :=
      tendsto_finsetSum _ fun k _ => hlim k (cauchyBCF hz.ne' j k)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with r hr
    have h2 := congrFun ((ballCauchyIntegral_slice hf hr.1 hr.2 z).2 hz) j
    rw [ballCauchyIntegral_apply hz.ne'
      (isBallHardyPlus_slice_and_ballPoissonIntegral hf hr.1 hr.2).1.1 j] at h2
    rw [Pi.zero_apply] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun k _ =>
      integral_congr_ae (Eventually.of_forall fun u => by simp only [hgr r hr])
  · rw [← hpois x hx, smul_smul, inv_mul_cancel₀ hω, one_smul]

/-- **[BVA89, Theorem 3.4], `H_p^{(1)} ⊆ H_p^{(2)}`, `p > 1`**: a left monogenic `f` in the unit
ball with `sup_{r<1} ∫ |f(rξ)|ᵖ dσ(ξ) < ∞` is `ω⁻¹ P[F]` for an `F ∈ L_p⁺`: the slices `f(r ·)`,
bounded in `Lᵖ`, have a weak limit `F` along an ultrafilter finer than `r → 1⁻`
(`exists_ultrafilter_tendsto_integral_mul`), and `isBallHardyPlus_and_eq_of_tendsto`. -/
theorem exists_isBallHardyPlus_of_bounded_means {p : ℝ} (hp : 1 < p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {M : ℝ}
    (hM : ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p ∂sphereMeasure (n + 1) ≤ M) :
    ∃ F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1), IsBallHardyPlus F ∧
      MemLp (fun u => 𝔈 (n + 1) (F u)) (ENNReal.ofReal p) (sphereMeasure (n + 1)) ∧
      ∀ x, euclideanNormSq x < 1 →
        𝔈 (n + 1) (f x) = ((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := by linarith
  have hgb : ∀ r k, eLpNorm (ballSliceCoord f r k) (ENNReal.ofReal p) (sphereMeasure (n + 1)) ≤
      ENNReal.ofReal (max M 0) ^ (1 / p) := fun r k => by
    unfold ballSliceCoord; split_ifs with hr
    · exact eLpNorm_slice_apply_le hf hp0 hr.1.le hr.2 (hM r ⟨hr.1.le, hr.2⟩) k
    · simp
  obtain ⟨U, hUl, h, hhm, hlim⟩ := ClassicalAnalysis.exists_ultrafilter_tendsto_integral_mul hpq
    (𝓝[<] (1 : ℝ)) (ballSliceCoord f) (measurable_ballSliceCoord hf)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hgb
  obtain ⟨hF, hrep⟩ := isBallHardyPlus_and_eq_of_tendsto hf hUl
    (fun k => (hhm k).2.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)) hlim
  refine ⟨_, hF, ?_, hrep⟩
  simp only [LinearEquiv.apply_symm_apply]
  exact memLp_pi_iff.2 fun k => (hhm k).2

/-! ## Poisson integrals of `Lᵖ` functions have bounded means [BVA89, Lemma 3.3] -/

/-- **The Poisson kernel is symmetric on the slices**: `P(r u, v) = P(r v, u)` for `u, v` unit. -/
theorem poisson_slice_symm (r : ℝ) (u v : unitSphere (n + 1)) :
    (1 - euclideanNormSq (r • 𝔢 (n + 1) u)) /
        euclideanNorm (r • 𝔢 (n + 1) u - 𝔢 (n + 1) v) ^ (n + 1) =
      (1 - euclideanNormSq (r • 𝔢 (n + 1) v)) /
        euclideanNorm (r • 𝔢 (n + 1) v - 𝔢 (n + 1) u) ^ (n + 1) := by
  have hs : ∀ w : unitSphere (n + 1), euclideanNormSq (r • 𝔢 (n + 1) w) = r ^ 2 := fun w => by
    rw [← sq_euclideanNorm, euclideanNorm_smul, euclideanNorm_euclideanSpaceEquiv,
      mem_unitSphere_iff.1 w.2, mul_one, sq_abs]
  have hn : euclideanNorm (r • 𝔢 (n + 1) u - 𝔢 (n + 1) v) =
      euclideanNorm (r • 𝔢 (n + 1) v - 𝔢 (n + 1) u) := by
    rw [← map_smul, ← map_sub, ← map_smul, ← map_sub, euclideanNorm_euclideanSpaceEquiv,
      euclideanNorm_euclideanSpaceEquiv]
    have h := norm_smul_sub_sq_of_mem_unitSphere u v r
    have h' := norm_smul_sub_sq_of_mem_unitSphere v u r
    rw [real_inner_comm] at h'
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h.trans h'.symm)
  rw [hs, hs, hn]

theorem poisson_nonneg {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1)
    (u : unitSphere (n + 1)) :
    0 ≤ (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) u) ^ (n + 1) :=
  div_nonneg (by linarith) (pow_nonneg (euclideanNorm_nonneg _) _)

/-- `∫ P(x, ·) dσ = ω` in `lintegral` form. -/
theorem lintegral_poisson_eq (hn : 1 ≤ n) {x : EuclideanPoint (n + 1)}
    (hx : euclideanNormSq x < 1) :
    ∫⁻ u, ENNReal.ofReal ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) u) ^ (n + 1))
      ∂sphereMeasure (n + 1) = ENNReal.ofReal ((sphereMeasure (n + 1)).real univ) := by
  have hne : (univ : Set (unitSphere (n + 1))).Nonempty := by
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 1)))
      (x := 0) (r := 1)).2 zero_le_one
    exact ⟨⟨u, hu⟩, mem_univ _⟩
  obtain ⟨η₀, -⟩ := hne
  rw [← integral_poisson_eq (by omega) η₀ hx, ofReal_integral_eq_lintegral_ofReal
    (f := fun u : unitSphere (n + 1) =>
      (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) u) ^ (n + 1))
    ((poissonBCF hx).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall (poisson_nonneg hx))]

/-- **Jensen's inequality for the Poisson kernel**, by Hölder: for `a ≥ 0` and `p ≥ 1`,
`(ω⁻¹ ∫ P(x, v) a(v) dσ(v))ᵖ ≤ ω⁻¹ ∫ P(x, v) a(v)ᵖ dσ(v)`. -/
theorem lintegral_poisson_rpow_le (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {a : unitSphere (n + 1) → ℝ≥0∞} (ha : AEMeasurable a (sphereMeasure (n + 1)))
    {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1) :
    ((ENNReal.ofReal ((sphereMeasure (n + 1)).real univ))⁻¹ *
        ∫⁻ v, ENNReal.ofReal ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) v) ^ (n + 1)) *
          a v ∂sphereMeasure (n + 1)) ^ p ≤
      (ENNReal.ofReal ((sphereMeasure (n + 1)).real univ))⁻¹ *
        ∫⁻ v, ENNReal.ofReal ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) v) ^ (n + 1)) *
          a v ^ p ∂sphereMeasure (n + 1) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [ENNReal.rpow_one, le_refl]
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  set ω := (sphereMeasure (n + 1)).real univ
  have hω0 : 0 < ω := sphereMeasure_real_univ_pos (by omega)
  set ω' := ENNReal.ofReal ω
  have hω'0 : ω' ≠ 0 := by simpa [ω'] using hω0
  have hω't : ω' ≠ ∞ := ENNReal.ofReal_ne_top
  set P : unitSphere (n + 1) → ℝ≥0∞ := fun v =>
    ENNReal.ofReal ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) v) ^ (n + 1))
  set J := ∫⁻ v, P v * a v ^ p ∂sphereMeasure (n + 1)
  have hPm : Measurable P := ENNReal.measurable_ofReal.comp (poissonBCF hx).continuous.measurable
  -- Hölder: `∫ P a ≤ (∫ P)^{1/q} (∫ P aᵖ)^{1/p}`
  have h2 : ∫⁻ v, P v * a v ∂sphereMeasure (n + 1) ≤ ω' ^ (1 / q) * J ^ (1 / p) := by
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereMeasure (n + 1)) hpq.symm
      (f := fun v => P v ^ (1 / q)) (g := fun v => P v ^ (1 / p) * a v)
      (hPm.pow_const _).aemeasurable ((hPm.pow_const _).aemeasurable.mul ha)
    have hfg : ∀ v, P v ^ (1 / q) * (P v ^ (1 / p) * a v) = P v * a v := fun v => by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := P v) (1 / q) (1 / p) (by positivity)
          (by positivity),
        show 1 / q + 1 / p = 1 by rw [one_div, one_div, add_comm]; exact hpq.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have hf : ∀ v, (P v ^ (1 / q)) ^ q = P v := fun v => by
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
    have hg : ∀ v, (P v ^ (1 / p) * a v) ^ p = P v * a v ^ p := fun v => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, hfg, hf, hg] at hH
    rwa [lintegral_poisson_eq hn hx] at hH
  have h3 : ω'⁻¹ * ω' ^ (1 / q) = ω'⁻¹ ^ (1 / p) := by
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hω'0 hω't, ← ENNReal.rpow_mul]
    congr 1
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have h4 : ω'⁻¹ * ∫⁻ v, P v * a v ∂sphereMeasure (n + 1) ≤ (ω'⁻¹ * J) ^ (1 / p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← h3, mul_assoc]
    gcongr
  calc (ω'⁻¹ * ∫⁻ v, P v * a v ∂sphereMeasure (n + 1)) ^ p ≤ ((ω'⁻¹ * J) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h4 hp0.le
    _ = ω'⁻¹ * J := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

/-- **Jensen's inequality for the Poisson integral**:
`|ω⁻¹ P[F](x)|ᵖ ≤ ω⁻¹ ∫ P(x, v) |F(v)|ᵖ dσ(v)`, `p ≥ 1`. -/
theorem enorm_poisson_rpow_le (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (hFm : AEStronglyMeasurable (fun u => 𝔈 (n + 1) (F u)) (sphereMeasure (n + 1)))
    (hx : euclideanNormSq x < 1) :
    ‖((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x‖ₑ ^ p ≤
      (ENNReal.ofReal ((sphereMeasure (n + 1)).real univ))⁻¹ *
        ∫⁻ v, ENNReal.ofReal ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) v) ^ (n + 1)) *
          ‖𝔈 (n + 1) (F v)‖ₑ ^ p ∂sphereMeasure (n + 1) := by
  have hω0 : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (by omega)
  have h1 : ‖ballPoissonIntegral F x‖ₑ ≤ ∫⁻ v, ENNReal.ofReal ((1 - euclideanNormSq x) /
      euclideanNorm (x - 𝔢 (n + 1) v) ^ (n + 1)) * ‖𝔈 (n + 1) (F v)‖ₑ ∂sphereMeasure (n + 1) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
    rw [eNorm_smul, Real.eNorm_eq_ofReal (poisson_nonneg hx v)]
  have hω : ‖((sphereMeasure (n + 1)).real univ)⁻¹‖ₑ =
      (ENNReal.ofReal ((sphereMeasure (n + 1)).real univ))⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos hω0]
  refine (ENNReal.rpow_le_rpow ?_ (by linarith)).trans
    (lintegral_poisson_rpow_le hn hp hFm.eNorm hx)
  rw [eNorm_smul, hω]
  gcongr

theorem continuous_poisson_slice {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun uv : unitSphere (n + 1) × unitSphere (n + 1) =>
      (1 - euclideanNormSq (r • 𝔢 (n + 1) uv.1)) /
        euclideanNorm (r • 𝔢 (n + 1) uv.1 - 𝔢 (n + 1) uv.2) ^ (n + 1) := by
  have hc1 : Continuous fun uv : unitSphere (n + 1) × unitSphere (n + 1) => r • 𝔢 (n + 1) uv.1 :=
    (continuous_const (y := r)).smul ((continuous_sphere_coe (n := n)).comp continuous_fst) |>.congr
      fun _ => rfl
  have hc2 : Continuous fun uv : unitSphere (n + 1) × unitSphere (n + 1) => 𝔢 (n + 1) uv.2 :=
    (continuous_sphere_coe (n := n)).comp continuous_snd
  refine (continuous_const.sub ((contDiff_euclideanNormSq (k := 0)).continuous.comp hc1)).div
    ((continuous_euclideanNorm.comp (hc1.sub hc2)).pow _) fun uv => pow_ne_zero _ fun h => ?_
  have h1 := euclideanNorm_smul_euclideanSpaceEquiv hr0 uv.1
  have h2 : euclideanNorm (𝔢 (n + 1) uv.2) = 1 := by
    simpa using euclideanNorm_smul_euclideanSpaceEquiv zero_le_one uv.2
  rw [← norm_euclideanSpaceEquiv_symm, norm_eq_zero, map_sub, sub_eq_zero] at h
  have := congrArg euclideanNorm (congrArg (𝔢 (n + 1)) h)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [h1, h2] at this
  linarith

/-- **[BVA89, Lemma 3.3] for monogenic Poisson integrals, `p > 1`**: if `f = ω⁻¹ P[F]` in the ball,
`F ∈ Lᵖ`, then `∫ |f(rξ)|ᵖ dσ(ξ) ≤ ∫ |F|ᵖ dσ` for every `r < 1`: Jensen's inequality for the
Poisson kernel, Tonelli, and `∫ P(rξ, η) dσ(ξ) = ∫ P(rη, ξ) dσ(ξ) = ω`. -/
theorem integral_slice_rpow_le (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hFm : AEStronglyMeasurable (fun u => 𝔈 (n + 1) (F u)) (sphereMeasure (n + 1)))
    (hFp : MemLp (fun u => 𝔈 (n + 1) (F u)) (ENNReal.ofReal p) (sphereMeasure (n + 1)))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1})
    (hrep : ∀ x, euclideanNormSq x < 1 →
      𝔈 (n + 1) (f x) = ((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p ∂sphereMeasure (n + 1) ≤
      (∫⁻ v, ‖𝔈 (n + 1) (F v)‖ₑ ^ p ∂sphereMeasure (n + 1)).toReal := by
  have hp0 : 0 < p := by linarith
  set σ := sphereMeasure (n + 1)
  set ω := σ.real univ
  have hω0 : 0 < ω := sphereMeasure_real_univ_pos (by omega)
  set ω' := ENNReal.ofReal ω
  have hω'0 : ω' ≠ 0 := by simpa [ω'] using hω0
  have hω't : ω' ≠ ∞ := ENNReal.ofReal_ne_top
  set a : unitSphere (n + 1) → ℝ≥0∞ := fun v => ‖𝔈 (n + 1) (F v)‖ₑ
  set K : unitSphere (n + 1) → unitSphere (n + 1) → ℝ≥0∞ := fun u v =>
    ENNReal.ofReal ((1 - euclideanNormSq (r • 𝔢 (n + 1) u)) /
      euclideanNorm (r • 𝔢 (n + 1) u - 𝔢 (n + 1) v) ^ (n + 1))
  have hin : ∀ w : unitSphere (n + 1), euclideanNormSq (r • 𝔢 (n + 1) w) < 1 := fun w => by
    rw [euclideanNormSq_lt_one_iff, euclideanNorm_smul_euclideanSpaceEquiv hr0]; exact hr1
  have hfin : ∫⁻ v, a v ^ p ∂σ ≠ ∞ := by
    have h := hFp.ne
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hFm,
      ENNReal.toReal_ofReal hp0.le] at h
    intro h'
    exact h (by rw [h', ENNReal.top_rpow_of_pos (by positivity)])
  have hc := continuous_slice hf hr0 hr1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
    (hc.norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable]
  refine ENNReal.toReal_mono hfin ?_
  have hK : ∀ v, ∫⁻ u, K u v ∂σ = ω' := fun v => by
    simp only [K, poisson_slice_symm r _ v]
    exact lintegral_poisson_eq hn (hin v)
  calc ∫⁻ u, ENNReal.ofReal (‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p) ∂σ
      = ∫⁻ u, ‖ω⁻¹ • ballPoissonIntegral F (r • 𝔢 (n + 1) u)‖ₑ ^ p ∂σ :=
        lintegral_congr fun u => by
          rw [← hrep _ (hin u), ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    _ ≤ ∫⁻ u, ω'⁻¹ * ∫⁻ v, K u v * a v ^ p ∂σ ∂σ :=
        lintegral_mono fun u => enorm_poisson_rpow_le hn hp hFm (hin u)
    _ = ω'⁻¹ * ∫⁻ v, ∫⁻ u, K u v * a v ^ p ∂σ ∂σ := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hω'0), lintegral_lintegral_swap]
        exact (ENNReal.measurable_ofReal.comp (continuous_poisson_slice hr0 hr1).measurable
          ).aemeasurable.mul (hFm.eNorm.pow_const p).comp_snd
    _ = ω'⁻¹ * ∫⁻ v, ω' * a v ^ p ∂σ := by
        congr 1
        refine lintegral_congr fun v => ?_
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top), hK v]
    _ = ∫⁻ v, a v ^ p ∂σ := by
        rw [lintegral_const_mul' _ _ hω't, ← mul_assoc, ENNReal.inv_mul_cancel hω'0 hω't, one_mul]

/-- **[BVA89, Theorem 3.4] for `1 < p < ∞`**: `H_p^{(1)} = H_p^{(2)}`, `m = n + 1 ≥ 2`. -/
theorem bounded_means_iff_poisson (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) :
    (∃ M : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p ∂sphereMeasure (n + 1) ≤ M) ↔
    ∃ F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1), IsBallHardyPlus F ∧
      MemLp (fun u => 𝔈 (n + 1) (F u)) (ENNReal.ofReal p) (sphereMeasure (n + 1)) ∧
      ∀ x, euclideanNormSq x < 1 →
        𝔈 (n + 1) (f x) = ((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x := by
  refine ⟨fun ⟨M, hM⟩ => exists_isBallHardyPlus_of_bounded_means hp hf hM, ?_⟩
  rintro ⟨F, hF, hFp, hrep⟩
  exact ⟨_, fun r hr => integral_slice_rpow_le hn hp.le hF.1.aestronglyMeasurable hFp hf hrep
    hr.1 hr.2⟩

end CliffordAnalysis
