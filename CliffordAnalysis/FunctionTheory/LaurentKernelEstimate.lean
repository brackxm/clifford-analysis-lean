/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Evaluation
public import CliffordAnalysis.Harmonic.LaurentKernel
public import CliffordAnalysis.CKSmooth.PlaneWave
public import CliffordAnalysis.Distribution.FundamentalSolution

/-!
# The estimate for `qₖ(u, y)` and `H(u, y)` in `y`

[BDS82, 15.8.1–15.8.3, pp. 132–134]: `|qₖ(u, y)| ≤ C bₖ |u|ᵏ/|y|^{k+n−1}` with `bₖ` polynomial in `k`,
the source's estimate; consequently `H(u, y) = ∑ qₖ(u, y)/k!` is monogenic in `y ∈ ℝⁿ ∖ {0}` and
tends to `0` as `y → ∞`.

## The argument

On the sphere, `∑ rᵏ qₖ(ω, η) = E(η − rω)` (`hasSum_laurentKernel`) and
`∑ rᵏ K_k(ω, η) = (1 + r ω η)/(σ |rω − η|ⁿ)` [DSS92, II.1.6.1, (1.7)] differ by the factor `−σ⁻¹ η`
on the right, `(η − rω) η = −(1 + r ω η)`, so `qₖ(ω, η) = σ K_k(ω, η) η` and the uniform kernel bound
(`exists_norm_sphericalMonogenicKernel_le_uniform`) applies; homogeneity in `u` and in `y`
(`laurentKernel_smul`, `laurentKernel_smul_right`) gives the general estimate. With `bₖ ≤ M 2ᵏ` the
series for `H` converges uniformly on `|y| ≥ δ`, and each `qₖ(u, ·)` is monogenic there
(`isOuterSphericalMonogenic_laurentKernelFun`).

## Main results

* `rightMulCoord_laurentKernel` — `qₖ(ω, η) η = −σ K_k(ω, η)` on the sphere.
* `exists_norm_laurentKernel_le_uniform` — **the estimate** of [BDS82, 15.8.1].
* `laurentExpKernelFun`, `laurentExpKernelFun_monogenic`, `tendsto_laurentExpKernel_cocompact` —
  **`H(u, ·)` is monogenic off the origin and vanishes at infinity** [BDS82, 15.8.3].
* `laurentKernelFun_smoothRightMonogenicOnNhd`, `laurentExpKernelFun_smoothMonogenic` — right
  monogenicity in `y` as well, through reversion.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `E(η − rω) η = −|rω − η|^{−n} (1 + r ω η)` for unit `η`: `η² = −1`. -/
theorem cauchyKernel_sub_mul_ι (ω η : unitSphere n) (r : ℝ) :
    cauchyKernel n (euclideanSpaceEquiv n ((η : 𝔼) - r • (ω : 𝔼))) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) =
      -((‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) := by
  have hη : ∑ k, euclideanSpaceEquiv n (η : 𝔼) k ^ 2 = 1 := sum_sq_of_mem_unitSphere η.2
  rw [cauchyKernel_eq_smul_ι, euclideanNormSq_euclideanSpaceEquiv_apply, map_sub, map_smul,
    map_sub, map_smul, smul_mul_assoc, sub_mul, ι_mul_ι_self_of_unit hη, smul_mul_assoc, norm_sub_rev]
  have hp : (‖r • (ω : 𝔼) - η‖ ^ 2) ^ (-(n : ℝ) / 2) = (‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ := by
    rw [← Real.rpow_natCast (‖r • (ω : 𝔼) - η‖) 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  rw [hp, ← smul_neg, neg_add, ← sub_eq_add_neg]

/-- Right multiplication by `η`, on coordinates. -/
def rightMulCoord (η : unitSphere n) : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  (cliffordMulCoord n).flip (euclideanCliffordCoordinateEquiv n
    (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))

/-- Unfolding `rightMulCoord`. -/
theorem rightMulCoord_apply (η : unitSphere n) (a : EuclideanCliffordAlgebra n) :
    rightMulCoord η (euclideanCliffordCoordinateEquiv n a) = euclideanCliffordCoordinateEquiv n
      (a * CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) := by
  simp [rightMulCoord, cliffordMulCoord_apply]

/-- **`qₖ(ω, η) η = −σ K_k(ω, η)`** for unit `ω`, `η`, `n ≥ 3`: `∑ rᵏ qₖ(ω, η) = E(η − rω)` and
`∑ rᵏ K_k(ω, η) = (1 + r ω η)/(σ |rω − η|ⁿ)` [DSS92, II.1.6.1, (1.7)], compared coefficientwise. -/
theorem rightMulCoord_laurentKernel (hn : 3 ≤ n) (ω η : unitSphere n) (k : ℕ) :
    rightMulCoord η (laurentKernel n k ω η) = -((sphereMeasure n).real Set.univ) •
      euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η) := by
  set σ := (sphereMeasure n).real Set.univ
  have hη0 : (η : 𝔼) ≠ 0 := by
    intro h; have := η.2; simp [unitSphere, h] at this
  funext S
  have hcoef := eq_of_eventually_hasSum_pow_mul
    (a := fun k => rightMulCoord η (laurentKernel n k ω η) S)
    (b := fun k => (-σ • euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η)) S) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with r hr
      have hr' : |r| < 1 := by simpa [Real.norm_eq_abs] using hr
      have hA := hasSum_laurentKernel (by omega) (u := r • (ω : 𝔼)) (y := (η : 𝔼)) (by
        rw [norm_smul, Real.norm_eq_abs]; simpa using hr')
      have hA' := (rightMulCoord η).hasSum hA
      have hB := (hasSum_pow_smul_sphericalMonogenicKernel hn ω η hr').const_smul (-σ)
      have hsum : rightMulCoord η (cliffordCoordinatesL2 (cauchyKernel n) ((η : 𝔼) - r • (ω : 𝔼))) =
          -σ • euclideanCliffordCoordinateEquiv n
            (((σ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹) • (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n)
              (euclideanSpaceEquiv n ω) * CliffordAlgebra.ι (euclideanQuadraticForm n)
                (euclideanSpaceEquiv n η)))) := by
        have hσ : σ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
        rw [show cliffordCoordinatesL2 (cauchyKernel n) ((η : 𝔼) - r • (ω : 𝔼)) =
          euclideanCliffordCoordinateEquiv n (cauchyKernel n (euclideanSpaceEquiv n
            ((η : 𝔼) - r • (ω : 𝔼)))) from rfl, rightMulCoord_apply, cauchyKernel_sub_mul_ι,
          ← map_smul, mul_inv, smul_smul, ← mul_assoc, neg_mul, mul_inv_cancel₀ hσ, neg_one_mul,
          neg_smul, map_neg]
      refine ⟨rightMulCoord η (cliffordCoordinatesL2 (cauchyKernel n) ((η : 𝔼) - r • (ω : 𝔼))) S, ?_, ?_⟩
      · refine (Pi.hasSum.1 hA' S).congr_fun fun k => ?_
        rw [laurentKernel_smul (by omega) hη0, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rw [hsum]
        refine (Pi.hasSum.1 hB S).congr_fun fun k => ?_
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        ring)
  exact congrFun hcoef k

/-- `(w η) η = −w`. -/
theorem rightMulCoord_rightMulCoord (η : unitSphere n) (w : EuclideanCliffordCoordinates n) :
    rightMulCoord η (rightMulCoord η w) = -w := by
  obtain ⟨a, rfl⟩ : ∃ a, euclideanCliffordCoordinateEquiv n a = w :=
    ⟨_, (euclideanCliffordCoordinateEquiv n).apply_symm_apply w⟩
  have hη : ∑ k, euclideanSpaceEquiv n (η : 𝔼) k ^ 2 = 1 := sum_sq_of_mem_unitSphere η.2
  rw [rightMulCoord_apply, rightMulCoord_apply, mul_assoc, ι_mul_ι_self_of_unit hη, mul_neg, mul_one,
    map_neg]

/-- **The estimate of [BDS82, 15.8.1, p. 133]**, `n ≥ 3`:
`|qₖ(u, y)| ≤ C bₖ |u|ᵏ / |y|^{k+n−1}`, `bₖ = (k + n − 2) C_k(1) + C_k′(1)` polynomial in `k`: on the
sphere `qₖ = σ K_k η` and the kernel bound of `exists_norm_sphericalMonogenicKernel_le_uniform`, then
homogeneity in `u` and `y`. -/
theorem exists_norm_laurentKernel_le_uniform (hn : 3 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (u y : 𝔼), y ≠ 0 →
      ‖laurentKernel n k u y‖ ≤ C * (((k : ℝ) + n - 2) *
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
          (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1) *
        (‖u‖ ^ k * ‖y‖ ^ (-((k : ℝ) + n - 1))) := by
  obtain ⟨A, hA, hK⟩ := exists_norm_sphericalMonogenicKernel_le_uniform hn
  set σ := (sphereMeasure n).real Set.univ
  set e := euclideanCliffordCoordinateEquiv n
  set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    (e.toLinearMap ∘ₗ (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ (euclideanSpaceEquiv n).toLinearMap)
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  refine ⟨σ * (‖cliffordMulCoord n‖ * ‖L‖) * A, by positivity, fun k u y hy => ?_⟩
  set b := ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
    (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1
  -- the case of unit vectors
  have hunit : ∀ ω η : unitSphere n, ‖laurentKernel n k ω η‖ ≤ σ * (‖cliffordMulCoord n‖ * ‖L‖) * A * b :=
    fun ω η => by
      have h1 : laurentKernel n k ω η = σ • rightMulCoord η (e (sphericalMonogenicKernel n k ω η)) := by
        have h := congrArg (rightMulCoord η) (rightMulCoord_laurentKernel hn ω η k)
        rw [rightMulCoord_rightMulCoord, map_smul] at h
        rw [← neg_neg (laurentKernel n k ω η), h, neg_smul, neg_neg]
      have hT : ‖rightMulCoord η‖ ≤ ‖cliffordMulCoord n‖ * ‖L‖ := by
        refine ((cliffordMulCoord n).flip.le_opNorm _).trans ?_
        rw [ContinuousLinearMap.opNorm_flip]
        refine mul_le_mul_of_nonneg_left ?_ (cliffordMulCoord n).opNorm_nonneg
        have h : ‖L η‖ ≤ ‖L‖ := by simpa using L.le_opNorm η
        exact h
      rw [h1, norm_smul, Real.norm_of_nonneg hσ.le]
      calc σ * ‖rightMulCoord η (e (sphericalMonogenicKernel n k ω η))‖
          ≤ σ * (‖cliffordMulCoord n‖ * ‖L‖ * (A * b)) :=
            mul_le_mul_of_nonneg_left (((rightMulCoord η).le_opNorm _).trans
              (mul_le_mul hT (hK k ω η) (norm_nonneg _) (by positivity))) hσ.le
        _ = σ * (‖cliffordMulCoord n‖ * ‖L‖) * A * b := by ring
  -- general `u`, `y` by homogeneity
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set η : unitSphere n := unitSphereNormalize hy
  have hyη : y = ‖y‖ • (η : 𝔼) := by
    simp [η, unitSphereNormalize, smul_smul, mul_inv_cancel₀ hy0.ne']
  obtain ⟨ω, hω⟩ : ∃ ω : unitSphere n, u = ‖u‖ • (ω : 𝔼) := by
    by_cases hu : u = 0
    · exact ⟨η, by simp [hu]⟩
    · exact ⟨unitSphereNormalize hu, by
        simp [unitSphereNormalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu)]⟩
  have hη0 : (η : 𝔼) ≠ 0 := by intro h; have := η.2; simp [unitSphere, h] at this
  rw [hω, laurentKernel_smul (by omega) hy, hyη, laurentKernel_smul_right (by omega) hη0 hy0,
    smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hb : 0 ≤ σ * (‖cliffordMulCoord n‖ * ‖L‖) * A * b := (norm_nonneg _).trans (hunit ω η)
  calc ‖u‖ ^ k * ‖y‖ ^ (-((k : ℝ) + n - 1)) * ‖laurentKernel n k ω η‖
      ≤ ‖u‖ ^ k * ‖y‖ ^ (-((k : ℝ) + n - 1)) * (σ * (‖cliffordMulCoord n‖ * ‖L‖) * A * b) :=
        mul_le_mul_of_nonneg_left (hunit ω η) (by positivity)
    _ = _ := by rw [← hω, ← hyη]; ring

/-- `bₖ ≤ M 2ᵏ`: `∑ bₖ 2^{−k}` converges. -/
theorem exists_gegenbauerBound_le_pow :
    ∃ M, ∀ k : ℕ, ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
      (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 ≤ M * 2 ^ k := by
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hr : |(1 / 2 : ℝ)| < 1 := by norm_num [abs_of_pos]
  have hA := (hasSum_add_sub_two_mul_gegenbauerPolynomial_eval_mul_pow n h1 hr).summable
  have hB := (hasSum_derivative_gegenbauerPolynomial_eval_mul_pow (((n : ℝ) - 2) / 2) h1 hr).summable
  obtain ⟨M, hM⟩ := (hA.add hB).tendsto_atTop_zero.bddAbove_range
  refine ⟨M, fun k => ?_⟩
  have hk := hM ⟨k, rfl⟩
  simp only at hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have : ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
      (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 =
      (((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * (1 / 2) ^ k +
        (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 * (1 / 2) ^ k) *
          2 ^ k := by
    rw [← add_mul, mul_assoc, ← mul_pow]
    norm_num
  rw [this]
  exact mul_le_mul_of_nonneg_right hk h2.le

/-- `|qₖ(u, y)|/k! ≤ C δ^{1−n} (2|u|/δ)ᵏ/k!` for `|y| ≥ δ > 0`, uniformly. -/
theorem exists_norm_laurentKernel_le_of_le_norm (hn : 3 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (u y : 𝔼) {δ : ℝ}, 0 < δ → δ ≤ ‖y‖ →
      ‖((k.factorial : ℝ))⁻¹ • laurentKernel n k u y‖ ≤
        C * δ ^ (1 - (n : ℝ)) * ((2 * ‖u‖ / δ) ^ k / k.factorial) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_uniform hn
  obtain ⟨M, hM⟩ := exists_gegenbauerBound_le_pow (n := n)
  refine ⟨C * max M 0, by positivity, fun k u y δ hδ hδy => ?_⟩
  have hy : y ≠ 0 := norm_pos_iff.1 (hδ.trans_le hδy)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hyk : ‖y‖ ^ (-((k : ℝ) + n - 1)) ≤ δ ^ (-((k : ℝ) + n - 1)) :=
    Real.rpow_le_rpow_of_nonpos hδ hδy (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have hδk : δ ^ (-((k : ℝ) + n - 1)) = δ ^ (1 - (n : ℝ)) * (δ ^ k)⁻¹ := by
    rw [show -((k : ℝ) + n - 1) = (1 - (n : ℝ)) + -(k : ℝ) by ring, Real.rpow_add hδ,
      Real.rpow_neg hδ.le, Real.rpow_natCast]
  have hb := hM k
  have hb0 : 0 ≤ ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
      (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 := by
    have ht : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have h1 := (abs_nonneg _).trans (abs_gegenbauerPolynomial_le hn k ht)
    have h2 := (abs_nonneg _).trans (abs_derivative_gegenbauerPolynomial_le hn k ht)
    have hk : (0 : ℝ) ≤ (k : ℝ) + n - 2 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  set b := ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
    (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1
  have hbM : b ≤ max M 0 * 2 ^ k := hb.trans (by gcongr; exact le_max_left _ _)
  have hδ1 : 0 ≤ δ ^ (1 - (n : ℝ)) := Real.rpow_nonneg hδ.le _
  calc ((k.factorial : ℝ))⁻¹ * ‖laurentKernel n k u y‖
      ≤ ((k.factorial : ℝ))⁻¹ * (C * b * (‖u‖ ^ k * ‖y‖ ^ (-((k : ℝ) + n - 1)))) :=
        mul_le_mul_of_nonneg_left (hq k u y hy) (by positivity)
    _ ≤ ((k.factorial : ℝ))⁻¹ * (C * (max M 0 * 2 ^ k) *
          (‖u‖ ^ k * (δ ^ (1 - (n : ℝ)) * (δ ^ k)⁻¹))) := by
        rw [← hδk]
        gcongr
    _ = C * max M 0 * δ ^ (1 - (n : ℝ)) * ((2 * ‖u‖ / δ) ^ k / k.factorial) := by
        rw [div_pow, mul_pow]
        field_simp

open Classical in
/-- `y ↦ H(u, y)` as a Clifford-valued function on `ℝⁿ ∖ {0}`, put `0` at the origin. -/
def laurentExpKernelFun (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => if x = 0 then 0 else
    (euclideanCliffordCoordinateEquiv n).symm (laurentExpKernel n u ((euclideanSpaceEquiv n).symm x))

/-- **`H(u, ·)` is monogenic on `ℝⁿ ∖ {0}`** [BDS82, 15.8.3, p. 134], `n ≥ 3`: its partial sums, outer
spherical monogenics, converge locally uniformly (Weierstrass). -/
theorem laurentExpKernelFun_monogenic (hn : 3 ≤ n) (u : 𝔼) :
    CliffordContDiffOn 2 (laurentExpKernelFun n u) {0}ᶜ ∧
      Set.EqOn (smoothDirac (laurentExpKernelFun n u)) 0 {0}ᶜ := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  have hΩ : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  -- the terms
  have hterm : ∀ k, CliffordContDiffOn 2 (fun x => ((k.factorial : ℝ))⁻¹ • laurentKernelFun n k u x) {0}ᶜ ∧
      Set.EqOn (smoothDirac fun x => ((k.factorial : ℝ))⁻¹ • laurentKernelFun n k u x) 0 {0}ᶜ := fun k => by
    obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1
      (isOuterSphericalMonogenic_laurentKernelFun (by omega) k u).1
    have h2 := hs.cliffordContDiffOn 2
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : cliffordCoordinates (fun x => ((k.factorial : ℝ))⁻¹ • laurentKernelFun n k u x) =
          ((k.factorial : ℝ))⁻¹ • cliffordCoordinates (laurentKernelFun n k u) := by
        funext x; simp [cliffordCoordinates]
      unfold CliffordContDiffOn; rw [hc]; exact h2.const_smul ((k.factorial : ℝ))⁻¹
    · have hd : DifferentiableAt ℝ (cliffordCoordinates (laurentKernelFun n k u)) x :=
        ((h2.differentiableOn (by norm_num)) x hx).differentiableAt (hΩ.mem_nhds hx)
      rw [smoothDirac_const_smul_apply hd, hD hx]
      simp
  set F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun N x =>
    ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • laurentKernelFun n k u x
  have hF : ∀ N, CliffordContDiffOn 2 (F N) {0}ᶜ ∧ Set.EqOn (smoothDirac (F N)) 0 {0}ᶜ := fun N => by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : cliffordCoordinates (F N) = fun x => ∑ k ∈ Finset.range N,
          cliffordCoordinates (fun x => ((k.factorial : ℝ))⁻¹ • laurentKernelFun n k u x) x := by
        funext x; simp [F, cliffordCoordinates, map_sum]
      unfold CliffordContDiffOn; rw [hc]
      exact ContDiffOn.sum fun k _ => (hterm k).1
    · rw [smoothDirac_finset_sum_apply _ hΩ (fun k _ => ((hterm k).1).of_le (by norm_num)) hx]
      exact Finset.sum_eq_zero fun k _ => (hterm k).2 hx
  refine smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn (by omega) hΩ (l := atTop)
    (Eventually.of_forall hF) ?_
  have hpre : e ⁻¹' ({0}ᶜ : Set (EuclideanPoint n)) = {y : 𝔼 | y ≠ 0} := by ext y; simp [e]
  rw [hpre, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne]
  intro K hK0 hK
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · rw [hKe]; exact tendstoUniformlyOn_empty
  obtain ⟨y₀, hy₀K, hy₀⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  have hδ : 0 < ‖y₀‖ := norm_pos_iff.2 (hK0 hy₀K)
  obtain ⟨C, hC, hbound⟩ := exists_norm_laurentKernel_le_of_le_norm hn
  have hsum : Summable fun k : ℕ => C * ‖y₀‖ ^ (1 - (n : ℝ)) * ((2 * ‖u‖ / ‖y₀‖) ^ k / k.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hU := tendstoUniformlyOn_tsum_nat hsum (s := K)
    (f := fun k y => ((k.factorial : ℝ))⁻¹ • laurentKernel n k u y) fun k y hy =>
      hbound k u y hδ (hy₀ hy)
  refine hU.congr ?_ |>.congr_right ?_
  · refine Eventually.of_forall fun N y hy => ?_
    have hy' : e y ≠ 0 := by simpa [e] using hK0 hy
    simp [F, cliffordCoordinatesL2, cliffordCoordinates, laurentKernelFun, hy', map_sum, e]
  · intro y hy
    have hy' : e y ≠ 0 := by simpa [e] using hK0 hy
    simp [cliffordCoordinatesL2, cliffordCoordinates, laurentExpKernelFun, hy', laurentExpKernel, e]

/-- **`H(u, y) → 0` as `y → ∞`** [BDS82, 15.8.3, p. 134], `n ≥ 3`: `|H(u, y)| ≤ S |y|^{1−n}` for `|y| ≥ 1`. -/
theorem tendsto_laurentExpKernel_cocompact (hn : 3 ≤ n) (u : 𝔼) :
    Tendsto (fun y => laurentExpKernel n u y) (cocompact 𝔼) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_laurentKernel_le_of_le_norm hn
  set S := ∑' k : ℕ, C * ((2 * ‖u‖) ^ k / k.factorial)
  have hsumS : Summable fun k : ℕ => C * ((2 * ‖u‖) ^ k / k.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hn1 : (1 - (n : ℝ)) < 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- `‖H(u, y)‖ ≤ S ‖y‖^{1−n}` for `‖y‖ ≥ 1`
  have hle : ∀ y : 𝔼, 1 ≤ ‖y‖ → ‖laurentExpKernel n u y‖ ≤ S * ‖y‖ ^ (1 - (n : ℝ)) := fun y hy => by
    have hy0 : 0 < ‖y‖ := one_pos.trans_le hy
    have hterm : ∀ k : ℕ, ‖((k.factorial : ℝ))⁻¹ • laurentKernel n k u y‖ ≤
        ‖y‖ ^ (1 - (n : ℝ)) * (C * ((2 * ‖u‖) ^ k / k.factorial)) := fun k => by
      refine (hbound k u y hy0 le_rfl).trans ?_
      have h1 : 2 * ‖u‖ / ‖y‖ ≤ 2 * ‖u‖ := div_le_self (by positivity) hy
      calc C * ‖y‖ ^ (1 - (n : ℝ)) * ((2 * ‖u‖ / ‖y‖) ^ k / k.factorial)
          ≤ C * ‖y‖ ^ (1 - (n : ℝ)) * ((2 * ‖u‖) ^ k / k.factorial) := by
            have : 0 ≤ C * ‖y‖ ^ (1 - (n : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hy0.le _)
            gcongr
        _ = ‖y‖ ^ (1 - (n : ℝ)) * (C * ((2 * ‖u‖) ^ k / k.factorial)) := by ring
    have hsm : Summable fun k : ℕ => ‖y‖ ^ (1 - (n : ℝ)) * (C * ((2 * ‖u‖) ^ k / k.factorial)) :=
      hsumS.mul_left _
    calc ‖laurentExpKernel n u y‖ ≤ ∑' k : ℕ, ‖y‖ ^ (1 - (n : ℝ)) * (C * ((2 * ‖u‖) ^ k / k.factorial)) :=
          tsum_of_norm_bounded hsm.hasSum hterm
      _ = S * ‖y‖ ^ (1 - (n : ℝ)) := by rw [tsum_mul_left, mul_comm]
  -- `‖y‖^{1−n} → 0`
  have hlim : Tendsto (fun y : 𝔼 => S * ‖y‖ ^ (1 - (n : ℝ))) (cocompact 𝔼) (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := (n : ℝ) - 1) (by linarith)).comp (tendsto_norm_cocompact_atTop (E := 𝔼))
    simpa [neg_sub] using h.const_mul S
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop (E := 𝔼)).eventually_ge_atTop 1] with y hy
  exact hle y hy

/-! ## Right monogenicity in `y` -/

/-- `qₖ(u, ·)` is reversion-invariant. -/
theorem smoothReverse_laurentKernelFun (k : ℕ) (u : 𝔼) :
    smoothReverse (laurentKernelFun n k u) = laurentKernelFun n k u := by
  funext x
  by_cases hx : x = 0
  · simp [smoothReverse, laurentKernelFun, hx]
  · apply (euclideanCliffordCoordinateEquiv n).injective
    have h := reverseCoordEquiv_laurentKernel (n := n) k u ((euclideanSpaceEquiv n).symm x)
    have e1 : euclideanCliffordCoordinateEquiv n (smoothReverse (laurentKernelFun n k u) x) =
        reverseCoordEquiv n (laurentKernel n k u ((euclideanSpaceEquiv n).symm x)) := by
      simp only [smoothReverse, laurentKernelFun, hx, ↓reduceIte]; rfl
    rw [e1, h]
    simp [laurentKernelFun, hx]

/-- **`qₖ(u, ·)` is right monogenic off the origin** [BDS82, 15.8.1, p. 133], `n ≥ 2`. -/
theorem laurentKernelFun_smoothRightMonogenicOnNhd (hn : 2 ≤ n) (k : ℕ) (u : 𝔼) :
    SmoothRightMonogenicOnNhd (laurentKernelFun n k u) {0}ᶜ := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse,
    smoothReverse_laurentKernelFun]
  exact (isOuterSphericalMonogenic_laurentKernelFun hn k u).1

/-- `H(u, ·)` is reversion-invariant. -/
theorem smoothReverse_laurentExpKernelFun (u : 𝔼) :
    smoothReverse (laurentExpKernelFun n u) = laurentExpKernelFun n u := by
  funext x
  by_cases hx : x = 0
  · simp [smoothReverse, laurentExpKernelFun, hx]
  · apply (euclideanCliffordCoordinateEquiv n).injective
    have h := (reverseCoordEquiv n).map_tsum (L := SummationFilter.unconditional ℕ)
      (f := fun k => ((k.factorial : ℝ))⁻¹ • laurentKernel n k u ((euclideanSpaceEquiv n).symm x))
    simp only [map_smul, reverseCoordEquiv_laurentKernel] at h
    have e1 : euclideanCliffordCoordinateEquiv n (smoothReverse (laurentExpKernelFun n u) x) =
        reverseCoordEquiv n (laurentExpKernel n u ((euclideanSpaceEquiv n).symm x)) := by
      simp only [smoothReverse, laurentExpKernelFun, hx, ↓reduceIte]; rfl
    rw [e1, laurentExpKernel, h]
    simp [laurentExpKernelFun, hx, laurentExpKernel]

/-- **`H(u, ·)` is left and right monogenic off the origin** [BDS82, 15.8.3, p. 134], `n ≥ 3`, smooth
(`smoothMonogenicOnNhd_of_cliffordContDiffOn`). -/
theorem laurentExpKernelFun_smoothMonogenic (hn : 3 ≤ n) (u : 𝔼) :
    SmoothMonogenicOnNhd (laurentExpKernelFun n u) {0}ᶜ ∧
      SmoothRightMonogenicOnNhd (laurentExpKernelFun n u) {0}ᶜ := by
  have hL := smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) isOpen_compl_singleton
    (laurentExpKernelFun_monogenic hn u).1 (laurentExpKernelFun_monogenic hn u).2
  refine ⟨hL, ?_⟩
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse,
    smoothReverse_laurentExpKernelFun]
  exact hL

/-- **The estimate for every `n ≥ 2`**: `|qₖ(u, y)| ≤ C (|u|/(θ|y|))ᵏ |y|^{1−n}` for every
`θ ∈ (0, 1)`. The Cauchy estimate for the homogeneous harmonic components of each coordinate of
`E` on `B̄(y, θ₁|y|)`, `θ < θ₁ < 1` (`exists_homogeneousHarmonic_eq_cliffordTaylorTerm`), with
`|E(z)| ≤ K |z|^{1−n}` on the sphere and `dim H_k ≤ B (θ₁/θ)ᵏ` from the zonal series
(`hasSum_pow_mul_zonalKernel`); no Gegenbauer polynomials, so `n = 2` included. -/
theorem exists_norm_laurentKernel_le_of_two_le (hn : 2 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (u y : 𝔼), y ≠ 0 →
      ‖laurentKernel n k u y‖ ≤ C * (‖u‖ / (θ * ‖y‖)) ^ k * ‖y‖ ^ (1 - (n : ℝ)) := by
  set θ₁ := (1 + θ) / 2 with hθ₁def
  have hθ₁0 : 0 < θ₁ := by positivity
  have hθ₁1 : θ₁ < 1 := by linarith
  have hθθ₁ : θ < θ₁ := by linarith
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  -- `dim H_k ≤ B (θ₁/θ)ᵏ`
  obtain ⟨ω₀, -⟩ := exists_eq_norm_smul_unitSphere (by omega) (0 : 𝔼)
  have hr : |θ / θ₁| < 1 := by
    rw [abs_of_pos (div_pos hθ0 hθ₁0), div_lt_one hθ₁0]; exact hθθ₁
  obtain ⟨B, hB⟩ := (hasSum_pow_mul_zonalKernel hn ω₀ ω₀ hr).summable.tendsto_atTop_zero
    |>.bddAbove_range
  have hdim : ∀ k, (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) ≤
      (max B 0 * σ) * (θ₁ / θ) ^ k := fun k => by
    have h := (hB ⟨k, rfl⟩).trans (le_max_left B 0)
    simp only [zonalKernel_self] at h
    have hp : 0 < (θ / θ₁) ^ k := pow_pos (div_pos hθ0 hθ₁0) k
    have h' : (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) ≤ max B 0 * σ / (θ / θ₁) ^ k := by
      rw [le_div_iff₀ hp]
      calc (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) * (θ / θ₁) ^ k
          = (θ / θ₁) ^ k * (Module.finrank ℝ (sphericalHarmonicLp n k) / σ) * σ := by
            field_simp
        _ ≤ max B 0 * σ := mul_le_mul_of_nonneg_right h hσ.le
    calc (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) ≤ max B 0 * σ / (θ / θ₁) ^ k := h'
      _ = max B 0 * σ * (θ₁ / θ) ^ k := by rw [div_eq_mul_inv, ← inv_pow, inv_div]
  -- the kernel on the sphere `|z − y| = θ₁|y|`
  obtain ⟨K₀, hK₀, hE⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le n
  set D := max B 0 * σ * (K₀ * (1 - θ₁) ^ (1 - (n : ℝ)))
  have hD : 0 ≤ D := by
    have : 0 ≤ (1 - θ₁) ^ (1 - (n : ℝ)) := Real.rpow_nonneg (by linarith) _
    positivity
  refine ⟨D, hD, fun k u y hy => ?_⟩
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  set R := θ₁ * ‖y‖
  have hR : 0 < R := mul_pos hθ₁0 hny
  have hB' : closedBall y R ⊆ euclideanSpaceEquiv n ⁻¹' ({0}ᶜ : Set (EuclideanPoint n)) := by
    refine (closedBall_subset_ball ?_).trans (ball_norm_subset_compl_zero y)
    simp only [R]; nlinarith
  set M := K₀ * ((1 - θ₁) * ‖y‖) ^ (1 - (n : ℝ))
  have hM : ∀ s, ∀ z ∈ sphere y R, |cliffordCoordinatesL2 (cauchyKernel n) z s| ≤ M := by
    intro s z hz
    have hz' : (1 - θ₁) * ‖y‖ ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le y z
      rw [mem_sphere, dist_eq_norm, norm_sub_rev] at hz
      simp only [R] at hz
      linarith
    have hpos : 0 < (1 - θ₁) * ‖y‖ := mul_pos (by linarith) hny
    calc |cliffordCoordinatesL2 (cauchyKernel n) z s|
        ≤ ‖cliffordCoordinatesL2 (cauchyKernel n) z‖ := by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ s
      _ ≤ K₀ * euclideanNorm (euclideanSpaceEquiv n z) ^ (1 - (n : ℝ)) := hE _
      _ ≤ M := by
          rw [euclideanNorm_euclideanSpaceEquiv]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hz'
            (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                linarith)) hK₀
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ((1 - θ₁) * ‖y‖) ^ (1 - (n : ℝ)) := Real.rpow_nonneg (by nlinarith) _
    positivity
  -- each coordinate
  have hcoord : ∀ s, |laurentKernel n k u y s| ≤
      (‖u‖ / R) ^ k * (Module.finrank ℝ (sphericalHarmonicLp n k) * M) := by
    intro s
    obtain ⟨p, -, -, -, -, hc⟩ := exists_homogeneousHarmonic_eq_cliffordTaylorTerm hn
      isOpen_compl_singleton cliffordContDiffOn_cauchyKernel eqOn_smoothDirac_cauchyKernel hR hB' s
    have h := hc M (hM s) k (-u)
    rw [norm_neg] at h
    simpa [laurentKernel] using h
  have hle : ‖laurentKernel n k u y‖ ≤
      (‖u‖ / R) ^ k * (Module.finrank ℝ (sphericalHarmonicLp n k) * M) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => by
      rw [Real.norm_eq_abs]; exact hcoord s
  refine hle.trans ?_
  have hsplit : ((1 - θ₁) * ‖y‖) ^ (1 - (n : ℝ)) =
      (1 - θ₁) ^ (1 - (n : ℝ)) * ‖y‖ ^ (1 - (n : ℝ)) :=
    Real.mul_rpow (by linarith) hny.le
  calc (‖u‖ / R) ^ k * (Module.finrank ℝ (sphericalHarmonicLp n k) * M)
      ≤ (‖u‖ / R) ^ k * ((max B 0 * σ * (θ₁ / θ) ^ k) * M) := by
        gcongr
        exact hdim k
    _ = D * ((‖u‖ / R) * (θ₁ / θ)) ^ k * ‖y‖ ^ (1 - (n : ℝ)) := by
        simp only [D, M, hsplit, mul_pow]; ring
    _ = D * (‖u‖ / (θ * ‖y‖)) ^ k * ‖y‖ ^ (1 - (n : ℝ)) := by
        congr 3
        simp only [R]
        field_simp

end CliffordAnalysis
