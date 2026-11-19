/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.RadonKernel
public import CliffordAnalysis.Hardy.CauchyTransform

/-!
# The generalized Radon transform of a density

[BDS82, 33.10–33.11, pp. 290–291], for densities on the real parameter space. For `φ` continuous
with compact support in `ℝⁿ`, the generalized Radon transform

`𝒫φ(x) = ∫ P(x, t) φ(t) dt`   (`generalizedRadonTransform`),

`P` the kernel of `CKSmooth/RadonKernel.lean`, is monogenic wherever `P(·, t)` is regular for every
`t ∈ supp φ` (`smoothCKMonogenicOnNhd_generalizedRadonTransform`): for `supp φ ⊆ {|tⱼ| ≤ Rⱼ}`, off
`x₀ = 0`
and in `∑ⱼ |xⱼ| Rⱼ < 1` (`smoothCKMonogenicOnNhd_generalizedRadonTransform_of_subset`). In the
source's region
`Π(R) = {|x₀| |R| + ∑ⱼ |xⱼ| Rⱼ < 1}` it is the series of inner spherical monogenics

`𝒫φ(x) = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt`   (`hasSum_generalizedRadonTransform`),

the source's (33.1) before its multinomial expansion: on the support `|ζ| ≤ q < 1`
(`hasSum_generalizedRadonTransform_of_le`, with `∑ₖ ‖∫ p(x, t)ᵏ φ(t) dt‖ < ∞`),
`‖p(x, t)ᵏ‖ ≤ B |ζ|ᵏ` uniformly in `t` (`exists_norm_planeWavePoly_pow_le`, through a bound on the
plane-wave homomorphisms uniform over the sphere, `exists_norm_planeWaveHom_le`), and the geometric
series is integrated term by term. The source's analytic functionals on complex polydiscs and the
characterization of the image of `𝒫` (33.11–33.13) are not formalized; the domains `Π̃(R)` and
`Π*(R)` of 33.12, for densities, are `Transform/RadonDomains.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The parameter `t ∈ ℝⁿ` in the Euclidean space. -/
abbrev radonParam (t : EuclideanPoint n) : 𝔼 := (euclideanSpaceEquiv n).symm t

theorem radonParam_apply (t : EuclideanPoint n) : euclideanSpaceEquiv n (radonParam t) = t :=
  (euclideanSpaceEquiv n).apply_symm_apply t

theorem norm_sq_radonParam (t : EuclideanPoint n) : ‖radonParam t‖ ^ 2 = ∑ j, t j ^ 2 := by
  rw [← sum_sq_euclideanSpaceEquiv_eq_norm_sq, radonParam_apply]

theorem radonDen_radonParam (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    radonDen (radonParam t) p = (1 - ∑ j, p.2 j * t j) ^ 2 + p.1 ^ 2 * ∑ j, t j ^ 2 := by
  rw [radonDen, norm_sq_radonParam, radonInner, radonParam_apply]

/-- **The generalized Radon transform of a density** [BDS82, 33.10, p. 290], real parameter:
`𝒫φ(x) = ∫ P(x, t) φ(t) dt`. -/
def generalizedRadonTransform (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ t, 𝕄 (𝔈 (radonKernel (radonParam t) p)) (u t))

@[deprecated (since := "2026-11-18")] alias radonTransform := generalizedRadonTransform

theorem radonKernel_zero (p : ℝ × EuclideanPoint n) : radonKernel (0 : 𝔼) p = 1 := by
  simp [radonKernel, radonDen, radonInner]

theorem euclideanCliffordCoordinateEquiv_radonKernel_radonParam (t : EuclideanPoint n)
    (p : ℝ × EuclideanPoint n) :
    𝔈 (radonKernel (radonParam t) p) = (radonDen (radonParam t) p)⁻¹ •
      ((1 - ∑ j, p.2 j * t j) • 𝔈 1 - p.1 • 𝔈 (ιₙ t)) := by
  rw [radonKernel, map_smul, map_sub, map_smul, map_smul, radonInner, radonParam_apply]

/-- **The Radon transform is monogenic** wherever `P(·, t)` is regular for every `t ∈ supp φ`. -/
theorem smoothCKMonogenicOnNhd_generalizedRadonTransform
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hUW : ∀ p ∈ U, ∀ t ∈ tsupport u, radonDen (radonParam t) p ≠ 0) :
    SmoothCKMonogenicOnNhd (generalizedRadonTransform u) U := by
  have hden : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      radonDen (radonParam q.2) q.1 := by
    simp only [radonDen_radonParam]
    fun_prop
  set W : Set ((ℝ × EuclideanPoint n) × EuclideanPoint n) :=
    {q | radonDen (radonParam q.2) q.1 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun hden.continuous continuous_const
  have hι : ContDiff ℝ ∞ fun v : EuclideanPoint n => 𝔈 (ιₙ v) :=
    (ckVectorCoordCLM n).contDiff
  refine smoothCKMonogenicOnNhd_integral_kernel_of_mem hu huc
    (G := fun t p => radonKernel (radonParam t) p) hW hU (fun p hp t ht => hUW p hp t ht) ?_ ?_
  · intro q hq
    simp only [euclideanCliffordCoordinateEquiv_radonKernel_radonParam]
    refine ContDiffAt.contDiffWithinAt ?_
    refine (hden.contDiffAt.inv hq).smul ?_
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
        1 - ∑ j, q.1.2 j * q.2 j := by fun_prop
    exact (h1.smul contDiff_const).contDiffAt.sub
      ((contDiff_fst.comp contDiff_fst).smul (hι.comp contDiff_snd)).contDiffAt
  · intro q hq
    by_cases ht : radonParam q.2 = 0
    · simp only [ht]
      have hc : (radonKernel (0 : 𝔼)) = fun _ => (1 : EuclideanCliffordAlgebra n) :=
        funext radonKernel_zero
      rw [hc]
      refine ⟨?_, ?_⟩
      · show ContDiffAt ℝ ∞ (fun _ => 𝔈 (1 : EuclideanCliffordAlgebra n)) q.1
        exact contDiffAt_const
      simp [smoothCKDirac, smoothCKTimeDerivative, smoothCKSpatialDirac, smoothDirac,
        smoothPartial_const]
      rfl
    · exact smoothCKMonogenicOnNhd_radonKernel ht q.1 hq

@[deprecated (since := "2026-11-18")] alias smoothCKMonogenicOnNhd_radonTransform :=
  smoothCKMonogenicOnNhd_generalizedRadonTransform

/-- **The Radon transform of a density supported in `|tⱼ| ≤ Rⱼ` is monogenic off `x₀ = 0` and in
`∑ⱼ |xⱼ| Rⱼ < 1`** [BDS82, 33.11, p. 290, the monogenicity]. -/
theorem smoothCKMonogenicOnNhd_generalizedRadonTransform_of_subset
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {R : Fin n → ℝ} (hsupp : tsupport u ⊆ {t | ∀ j, |t j| ≤ R j}) :
    SmoothCKMonogenicOnNhd (generalizedRadonTransform u)
      ({p | p.1 ≠ 0} ∪ {p | ∑ j, |p.2 j| * R j < 1}) := by
  refine smoothCKMonogenicOnNhd_generalizedRadonTransform hu huc
    ((isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_lt (by fun_prop) continuous_const)) fun p hp t ht => ?_
  rw [radonDen_radonParam]
  rcases hp with hp | hp
  · intro h0
    have h1 : 0 ≤ (1 - ∑ j, p.2 j * t j) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ p.1 ^ 2 * ∑ j, t j ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have h3 : p.1 ^ 2 * ∑ j, t j ^ 2 = 0 := by linarith
    have hp2 : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 hp
    have hs : ∑ j, t j ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left hp2
    have ht0 : ∀ j, t j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (t j)).1 hs j
        (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have : (1 - ∑ j, p.2 j * t j) ^ 2 = 1 := by simp [ht0]
    linarith
  · have hle : |∑ j, p.2 j * t j| ≤ ∑ j, |p.2 j| * R j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hsupp ht j) (abs_nonneg _)
    have hlt : ∑ j, p.2 j * t j < 1 := lt_of_le_of_lt (le_abs_self _) (hle.trans_lt hp)
    have h1 : 0 < (1 - ∑ j, p.2 j * t j) ^ 2 := by
      have : 0 < 1 - ∑ j, p.2 j * t j := by linarith
      positivity
    have h2 : 0 ≤ p.1 ^ 2 * ∑ j, t j ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    exact (add_pos_of_pos_of_nonneg h1 h2).ne'

@[deprecated (since := "2026-11-18")] alias smoothCKMonogenicOnNhd_radonTransform_of_subset :=
  smoothCKMonogenicOnNhd_generalizedRadonTransform_of_subset

/-- A bound for the plane-wave homomorphisms uniform over the sphere. -/
theorem exists_norm_planeWaveHom_le :
    ∃ B, 0 ≤ B ∧ ∀ (η : unitSphere n) (w : ℂ), ‖𝔈 (planeWaveHom η w)‖ ≤ B * ‖w‖ := by
  set L : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
    ckVectorCoordCLM n
  set E := euclideanSpaceEquiv n
  refine ⟨‖𝔈 1‖ + ‖L‖ * ‖(E : 𝔼 →L[ℝ] EuclideanPoint n)‖, by positivity, fun η w => ?_⟩
  have hη : ‖(η : 𝔼)‖ = 1 := by simp
  have hEη : ‖E η‖ ≤ ‖(E : 𝔼 →L[ℝ] EuclideanPoint n)‖ := by
    have := (E : 𝔼 →L[ℝ] EuclideanPoint n).le_opNorm (η : 𝔼)
    rwa [hη, mul_one] at this
  rw [planeWaveHom_apply, map_sub, map_smul, Algebra.algebraMap_eq_smul_one, map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h3 : ‖𝔈 (ιₙ (E η))‖ ≤ ‖L‖ * ‖(E : 𝔼 →L[ℝ] EuclideanPoint n)‖ :=
    (L.le_opNorm (E η)).trans (mul_le_mul_of_nonneg_left hEη (norm_nonneg _))
  calc |w.re| * ‖𝔈 1‖ + |w.im| * ‖𝔈 (ιₙ (E η))‖
      ≤ ‖w‖ * ‖𝔈 1‖ + ‖w‖ * (‖L‖ * ‖(E : 𝔼 →L[ℝ] EuclideanPoint n)‖) := by
        gcongr
    _ = _ := by ring

/-- A bound for the powers of `p(x, t)`: `‖p(x, t)ᵏ‖ ≤ B |ζ|ᵏ`, `ζ = ⟨x, t⟩ + i x₀ |t|`. -/
theorem exists_norm_planeWavePoly_pow_le :
    ∃ B, 0 ≤ B ∧ ∀ (t : 𝔼) (p : ℝ × EuclideanPoint n) (k : ℕ),
      ‖𝔈 (planeWavePoly t p ^ k)‖ ≤
        B * √(radonInner t p ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2) ^ k := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_planeWaveHom_le (n := n)
  refine ⟨max B ‖𝔈 1‖, le_max_of_le_left hB0, fun t p k => ?_⟩
  by_cases ht : t = 0
  · subst ht
    have h0 : planeWavePoly (0 : 𝔼) p = 0 := by simp [planeWavePoly]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [h0, zero_pow hk.ne', map_zero, norm_zero]
      positivity
  · set ζ := ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p
    have hp : planeWavePoly t p ^ k = planeWaveHom (unitSphereNormalize ht) (ζ ^ k) := by
      rw [map_pow, planeWaveHom_norm_mul_planeWaveCoord]
    have hζe : ζ = ((∑ j, p.2 j * euclideanSpaceEquiv n t j : ℝ) : ℂ) +
        ((p.1 * ‖t‖ : ℝ) : ℂ) * I := norm_mul_planeWaveCoord_unitSphereNormalize ht p
    have hζ : ‖ζ‖ = √(radonInner t p ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg ζ), Complex.sq_norm, hζe, Complex.normSq_add_mul_I]
      congr 1
      ring
    rw [hp]
    refine (hB _ _).trans ?_
    rw [norm_pow, hζ]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem radonInner_radonParam (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    radonInner (radonParam t) p = ∑ j, p.2 j * t j := by
  rw [radonInner, radonParam_apply]

theorem norm_radonParam (t : EuclideanPoint n) : ‖radonParam t‖ = √(∑ j, t j ^ 2) := by
  rw [← norm_sq_radonParam, Real.sqrt_sq (norm_nonneg _)]

/-- From `|⟨x, t⟩| + |x₀| |t| ≤ q` to `|ζ|² = ⟨x, t⟩² + x₀² |t|² ≤ q²`. -/
theorem radonInner_sq_add_le_of_le {t : EuclideanPoint n} {p : ℝ × EuclideanPoint n} {q : ℝ}
    (h : |∑ j, p.2 j * t j| + |p.1| * √(∑ j, t j ^ 2) ≤ q) :
    radonInner (radonParam t) p ^ 2 + p.1 ^ 2 * ‖radonParam t‖ ^ 2 ≤ q ^ 2 := by
  rw [radonInner_radonParam, norm_radonParam]
  have ha := abs_nonneg (∑ j, p.2 j * t j)
  have hb : 0 ≤ |p.1| * √(∑ j, t j ^ 2) := by positivity
  have e1 : (∑ j, p.2 j * t j) ^ 2 = |∑ j, p.2 j * t j| ^ 2 := (sq_abs _).symm
  have e2 : p.1 ^ 2 * √(∑ j, t j ^ 2) ^ 2 = (|p.1| * √(∑ j, t j ^ 2)) ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [e1, e2]
  nlinarith

/-- **The Radon transform as an absolutely convergent series** under the estimate
`|⟨x, t⟩| + |x₀| |t| ≤ q < 1` on the support: `𝒫φ(x) = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt`, in coordinates,
and `∑ₖ ‖∫ p(x, t)ᵏ φ(t) dt‖ < ∞`; the common step of [BDS82, 33.11, proof, p. 291] and
[BDS82, 33.12, p. 292]. -/
theorem hasSum_generalizedRadonTransform_of_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) {p : ℝ × EuclideanPoint n} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ t ∈ tsupport u, |∑ j, p.2 j * t j| + |p.1| * √(∑ j, t j ^ 2) ≤ q) :
    HasSum (fun k => ∫ t, 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t))
        (𝔈 (generalizedRadonTransform u p)) ∧
      Summable fun k => ‖∫ t, 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t)‖ := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_planeWavePoly_pow_le (n := n)
  have hζ : ∀ t ∈ tsupport u,
      radonInner (radonParam t) p ^ 2 + p.1 ^ 2 * ‖radonParam t‖ ^ 2 ≤ q ^ 2 :=
    fun t ht => radonInner_sq_add_le_of_le (hbound t ht)
  set F : ℕ → EuclideanPoint n → EuclideanCliffordCoordinates n :=
    fun k t => 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t)
  have hpwp : ∀ t, planeWavePoly (radonParam t) p =
      (∑ j, p.2 j * t j) • (1 : EuclideanCliffordAlgebra n) - p.1 • ιₙ t := fun t => by
    simp only [planeWavePoly, radonParam_apply]
  have hι : Continuous fun v : EuclideanPoint n => 𝔈 (ιₙ v) :=
    (ckVectorCoordCLM n).continuous
  have hc1 : Continuous fun t : EuclideanPoint n => 𝔈 (planeWavePoly (radonParam t) p) := by
    simp only [hpwp, map_sub, map_smul]
    exact ((continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).smul
      continuous_const).sub (hι.const_smul p.1)
  have hck : ∀ k,
      Continuous fun t : EuclideanPoint n => 𝔈 (planeWavePoly (radonParam t) p ^ k) := by
    intro k
    induction k with
    | zero => simpa using continuous_const
    | succ k ih =>
      have h : (fun t : EuclideanPoint n => 𝔈 (planeWavePoly (radonParam t) p ^ (k + 1))) =
          fun t => 𝕄 (𝔈 (planeWavePoly (radonParam t) p))
            (𝔈 (planeWavePoly (radonParam t) p ^ k)) := by
        funext t; rw [pow_succ', cliffordMulCoord_apply_coords]; simp
      rw [h]
      exact (𝕄).continuous₂.comp₂ hc1 ih
  have hFint : ∀ k, Integrable (F k) := fun k =>
    ((𝕄).continuous₂.comp₂ (hck k) hu).integrable_of_hasCompactSupport
      (HasCompactSupport.intro huc.isCompact fun t ht => by
        simp [Function.uncurry, image_eq_zero_of_notMem_tsupport ht])
  have hFbound : ∀ k t, ‖F k t‖ ≤ ‖𝕄‖ * (B * q ^ k) * ‖u t‖ := by
    intro k t
    by_cases ht : t ∈ tsupport u
    · have hs : √(radonInner (radonParam t) p ^ 2 + p.1 ^ 2 * ‖radonParam t‖ ^ 2) ≤ q :=
        calc √(radonInner (radonParam t) p ^ 2 + p.1 ^ 2 * ‖radonParam t‖ ^ 2) ≤ √(q ^ 2) :=
              Real.sqrt_le_sqrt (hζ t ht)
          _ = q := Real.sqrt_sq hq0
      calc ‖F k t‖ ≤ ‖𝕄‖ * ‖𝔈 (planeWavePoly (radonParam t) p ^ k)‖ * ‖u t‖ :=
            (𝕄).le_opNorm₂ _ _
        _ ≤ ‖𝕄‖ * (B * q ^ k) * ‖u t‖ := by
            gcongr
            exact (hB _ _ _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs k) hB0)
    · simp [F, image_eq_zero_of_notMem_tsupport ht]
  have hsum : Summable fun k => ∫ t, ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _)
      (fun k => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left (‖𝕄‖ * B * ∫ t, ‖u t‖))
    calc ∫ t, ‖F k t‖ ≤ ∫ t, ‖𝕄‖ * (B * q ^ k) * ‖u t‖ :=
          integral_mono (hFint k).norm
            ((hu.integrable_of_hasCompactSupport huc).norm.const_mul _) (hFbound k)
      _ = ‖𝕄‖ * B * (∫ t, ‖u t‖) * q ^ k := by rw [integral_const_mul]; ring
  have hpt : ∀ t, HasSum (fun k => F k t) (𝕄 (𝔈 (radonKernel (radonParam t) p)) (u t)) := by
    intro t
    by_cases ht : t ∈ tsupport u
    · by_cases ht0 : radonParam t = 0
      · have h0 : planeWavePoly (radonParam t) p = 0 := by simp [ht0, planeWavePoly]
        rw [ht0, radonKernel_zero]
        have hs := hasSum_single (f := fun k => F k t) 0 fun k hk => by
          simp [F, h0, zero_pow hk]
        convert hs using 1
        simp [F]
      · have h := (hasSum_planeWavePoly_pow_radonKernel ht0 (p := p)
          (by have := hζ t ht; nlinarith)).mapL ((𝕄).flip (u t))
        simpa [F] using h
    · simp only [F, image_eq_zero_of_notMem_tsupport ht, map_zero]
      exact hasSum_zero
  refine ⟨?_, Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => norm_integral_le_integral_norm _) hsum⟩
  have h := hasSum_integral_of_summable_integral_norm hFint hsum
  rw [generalizedRadonTransform, LinearEquiv.apply_symm_apply]
  convert h using 1
  exact integral_congr_ae (Eventually.of_forall fun t => (hpt t).tsum_eq.symm)

@[deprecated (since := "2026-11-18")] alias hasSum_radonTransform_of_le :=
  hasSum_generalizedRadonTransform_of_le

/-- **The Radon transform as a series of inner spherical monogenics** [BDS82, 33.11, (33.1),
p. 291]: for a density supported in `|tⱼ| ≤ Rⱼ` and `|x₀| |R| + ∑ⱼ |xⱼ| Rⱼ < 1`,
`𝒫φ(x) = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt`, in coordinates. -/
theorem hasSum_generalizedRadonTransform {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) {R : Fin n → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsupp : tsupport u ⊆ {t | ∀ j, |t j| ≤ R j}) {p : ℝ × EuclideanPoint n}
    (hp : |p.1| * √(∑ j, R j ^ 2) + ∑ j, |p.2 j| * R j < 1) :
    HasSum (fun k => ∫ t, 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t))
      (𝔈 (generalizedRadonTransform u p)) := by
  refine (hasSum_generalizedRadonTransform_of_le hu huc (add_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hR j))) hp fun t ht => ?_).1
  have hA : |∑ j, p.2 j * t j| ≤ ∑ j, |p.2 j| * R j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hsupp ht j) (abs_nonneg _)
  have hT : √(∑ j, t j ^ 2) ≤ √(∑ j, R j ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => by
      have := hsupp ht j
      nlinarith [abs_nonneg (t j), sq_abs (t j)])
  linarith [mul_le_mul_of_nonneg_left hT (abs_nonneg p.1)]

@[deprecated (since := "2026-11-18")] alias hasSum_radonTransform :=
  hasSum_generalizedRadonTransform

end CliffordAnalysis
