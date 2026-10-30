/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveConstantsEntire
public import CliffordAnalysis.GeneralizedPower.PlaneWaveHalfSpace
public import CliffordAnalysis.GeneralizedPower.OuterSpherical

/-!
# The plane-wave integrals at negative integer exponents

[DSS92, III.4.3, (4.11), p. 341; Theorem 4.3.8, pp. 346–347]. The library has (4.11) for real `α >
−1` (`GeneralizedPower/PlaneWaveConstantsNegative.lean`,
`GeneralizedPower/PlaneWaveCauchyTypeNegative.lean`). With the entire constants `C_j`, `S_j` of
`GeneralizedPower/PlaneWaveConstantsEntire.lean` it holds for **every real `α`**, on `{0 < ±x₀ <
|x|}`, `σ = σ(S^{n−2})`:

`C_α(Pₖ) = σ C_k(α) CK(|x|^{α−k} Pₖ) ∓ σ S_{k+1}(α) CK(x |x|^{α−k−1} Pₖ)`,
`S_α(Pₖ) = σ C_{k+1}(α) CK(x |x|^{α−k−1} Pₖ) ± σ S_k(α) CK(|x|^{α−k} Pₖ)`

(`eqOn_planeWaveIntegral_cpow_planeWaveConst`, `eqOn_planeWaveIntegral_cpow_planeWaveConst_neg`,
`S_{k+1}` here the source's `S_k`), the integrals `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ dσ` being well
defined off `x₀ = 0` for every `α`:

* `continuous_planeWaveIntegral_cpow_exponent` — the integrals are continuous in `α` off `x₀ = 0`
  (`continuous_parametric_integral_of_continuous`, `z^α` continuous in `(z, α)` on the slit plane);
* `continuousAt_innerGeneralizedPower_exponent`, `continuousAt_outerGeneralizedPower_exponent` — the
  generalized powers are continuous in their exponent: the hypergeometric coefficients `Aₗ(α)` are
  dominated, for `|α − α₀| < 1`, by the coefficients `|Aₗ(−R)|` of another series of radius `1`
  (`abs_generalizedPowerCoeff_le`);
* so (4.11) passes from `−1 < α < 0` to `α = −1` (`planeWaveRep_neg_one`), and from `α + 1` to `α`,
  `α ≠ −1`, by the recurrences (4.16), `D C_{α+1} = (α + 1) S_α`, `D S_{α+1} = −(α + 1) C_α`
  (`GeneralizedPower/PlaneWaveGlobal.lean`; `planeWaveRep_sphereMulWeight_of_succ`,
  `planeWaveRep_of_succ`), whose constants obey Corollary 4.3.4 and its companions
  (`planeWaveConstRe_succ`, …) for every real `α` (`planeWaveRep_of_gt_neg_one`).

At `α = −ℓ`, `ℓ = k + m + 2s` (`m = n`), one constant of each pair vanishes
(`planeWaveConstK_neg_eq_zero`, Lemma 4.3.7) and the remaining generalized powers are those of
degree `−n − 2s − k` and `−n − 2s − 1 − k`, monogenic off the origin
(`GeneralizedPower/OuterSpherical.lean`). **Theorem 4.3.8** on the half spaces `±x₀ > 0`
(`planeWaveIntegral_zpow_neg_eq`, `planeWaveIntegral_zpow_neg_sphereMulWeight_eq`,
`planeWaveIntegral_zpow_neg_succ_eq`, `planeWaveIntegral_zpow_neg_succ_sphereMulWeight_eq`, with
`Q = −J[(−1)ˢ CK(x^{2s} Pₖ)]` the continuation of `CK(x |x|^{−ℓ−k−1} Pₖ)` and
`P = J[(−1)ˢ CK(x^{2s+1} Pₖ)]` that of `CK(|x|^{−ℓ−1−k} Pₖ)`, `planeWaveOuterNeg`,
`planeWaveInnerNeg`):

`C^±_{−ℓ}(Pₖ) = ∓σ S_{k+1}(−ℓ) Q`,  `S^±_{−ℓ}(Pₖ) = σ C_{k+1}(−ℓ) Q`,
`C^±_{−ℓ−1}(Pₖ) = σ C_k(−ℓ−1) P`,  `S^±_{−ℓ−1}(Pₖ) = ±σ S_k(−ℓ−1) P`.

The source states the first and last for `m` even (its (i)) and the middle two for `m` odd (its
(ii)); the four hold for every `n ≥ 2`, the other parity making the right side `0` by Lemma 4.3.7
(i). In (i) the source prints `S^±_{−ℓ−1}(Pₖ) = A_{m−1} S_{k−1}(−ℓ−1) p_{−ℓ−1,k,m} Pₖ(ξ)` without
the sign `±` that (4.11) carries. As printed it fails on `x₀ < 0` for `P₀ = 1`, where the integral at
`(−1, 0)` is `(−1)^{ℓ/2} σ(S^{n−1}) ≠ 0` (`planeWaveIntegral_zpow_neg_succ_sphereMulWeight_ne_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The generalized powers are continuous in the exponent -/

/-- **A majorant of the hypergeometric coefficients**: for `|α| ≤ R` and `|ν + α − 2| ≤ R'`,
`|Aₗ(α, ν)| ≤ |Aₗ(−R, 2 + R − R')|`, the coefficients of a series of radius `1`. -/
theorem abs_generalizedPowerCoeff_le {α ν R R' : ℝ} (hR : |α| ≤ R) (hR' : |ν + α - 2| ≤ R')
    (l : ℕ) :
    |generalizedPowerCoeff α ν l| ≤ |generalizedPowerCoeff (-R) (2 + R - R') l| := by
  induction l with
  | zero => simp [generalizedPowerCoeff_zero]
  | succ l ih =>
    rw [generalizedPowerCoeff_succ, generalizedPowerCoeff_succ, abs_mul, abs_mul]
    have hl : (0 : ℝ) ≤ l := l.cast_nonneg
    have hd : (0 : ℝ) < (2 * l + 1) * (2 * l + 2) := by positivity
    obtain ⟨h1, h2⟩ := abs_le.1 hR
    obtain ⟨h3, h4⟩ := abs_le.1 hR'
    have h1' : |-((α - 2 * l) * (ν + α - 2 * l - 2)) / ((2 * l + 1) * (2 * l + 2))| ≤
        |-((-R - 2 * l) * (2 + R - R' + -R - 2 * l - 2)) / ((2 * l + 1) * (2 * l + 2))| := by
      rw [abs_div, abs_div, abs_of_pos hd, abs_neg, abs_neg, abs_mul, abs_mul]
      have hR0 := (abs_nonneg α).trans hR
      have hR0' := (abs_nonneg _).trans hR'
      have e1 : |α - 2 * l| ≤ |-R - 2 * l| := by
        rw [abs_of_nonpos (a := -R - 2 * l) (by linarith)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have e2 : |ν + α - 2 * l - 2| ≤ |2 + R - R' + -R - 2 * l - 2| := by
        rw [abs_of_nonpos (a := 2 + R - R' + -R - 2 * l - 2) (by linarith)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact div_le_div_of_nonneg_right (mul_le_mul e1 e2 (abs_nonneg _) (abs_nonneg _)) hd.le
    exact mul_le_mul h1' ih (abs_nonneg _) (abs_nonneg _)

theorem abs_generalizedPowerCoeffB_le_majorant {α ν R R' : ℝ} (hR : |α| ≤ R)
    (hR' : |ν + α - 2| ≤ R')
    (l : ℕ) :
    |generalizedPowerCoeffB α ν l| ≤ (R + 1) * |generalizedPowerCoeff (-R) (2 + R - R') l| := by
  rw [generalizedPowerCoeffB, abs_mul]
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hR
  obtain ⟨h1, h2⟩ := abs_le.1 hR
  refine mul_le_mul ?_ (abs_generalizedPowerCoeff_le hR hR' l) (abs_nonneg _) (by linarith)
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * l + 1),
    div_le_iff₀ (by positivity)]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem abs_generalizedPowerCoeffC_le_majorant {α ν R R' : ℝ} (hR : |α| ≤ R)
    (hR' : |ν + α - 2| ≤ R')
    (l : ℕ) :
    |generalizedPowerCoeffC α ν l| ≤ (R' + 1) * |generalizedPowerCoeff (-R) (2 + R - R') l| := by
  rw [generalizedPowerCoeffC, abs_mul]
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hR0 : 0 ≤ R' := (abs_nonneg _).trans hR'
  obtain ⟨h1, h2⟩ := abs_le.1 hR'
  refine mul_le_mul ?_ (abs_generalizedPowerCoeff_le hR hR' l) (abs_nonneg _) (by linarith)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * l + 1), div_le_iff₀ (by positivity)]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem continuous_generalizedPowerCoeff (ν : ℝ) (l : ℕ) : Continuous fun α =>
    generalizedPowerCoeff α ν l := by
  induction l with
  | zero => simp only [generalizedPowerCoeff_zero]; exact continuous_const
  | succ l ih =>
    simp only [generalizedPowerCoeff_succ]
    exact (by fun_prop : Continuous fun α : ℝ =>
      -((α - 2 * l) * (ν + α - 2 * l - 2)) / ((2 * l + 1) * (2 * l + 2))).mul ih

theorem continuous_generalizedPowerCoeffB (ν : ℝ) (l : ℕ) : Continuous fun α =>
    generalizedPowerCoeffB α ν l :=
  (by fun_prop : Continuous fun α : ℝ => -(α - 2 * l) / (2 * l + 1)).mul
    (continuous_generalizedPowerCoeff ν l)

theorem continuous_generalizedPowerCoeffC (ν : ℝ) (l : ℕ) : Continuous fun α =>
    generalizedPowerCoeffC α ν l :=
  (by fun_prop : Continuous fun α : ℝ => (ν + α - 2 - 2 * l) / (2 * l + 1)).mul
    (continuous_generalizedPowerCoeff ν l)

/-- A power series whose coefficients depend continuously on a parameter and are dominated near
`α₀` sums to a function continuous at `α₀`. -/
theorem continuousAt_realPowerSeries_param {c : ℝ → ℕ → ℝ} (hc : ∀ l, Continuous fun α => c α l)
    {t α₀ : ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ α, |α - α₀| < 1 → ∀ l, |c α l| * |t| ^ l ≤ u l) :
    ContinuousAt (fun α => realPowerSeries (c α) t) α₀ := by
  show ContinuousAt (fun α => ∑' l, c α l * t ^ l) α₀
  refine (continuousOn_tsum (fun l => ((hc l).mul continuous_const).continuousOn) hu
    fun l α hα => ?_).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_pow]
  exact hb α (by simpa [Real.dist_eq] using hα) l

/-- The parameters of the majorant at `α₀`. -/
theorem abs_le_of_abs_sub_lt {α α₀ ν : ℝ} (h : |α - α₀| < 1) :
    |α| ≤ |α₀| + 1 ∧ |ν + α - 2| ≤ |ν + α₀ - 2| + 1 := by
  have h1 := abs_sub_abs_le_abs_sub α α₀
  have h2 := abs_sub_abs_le_abs_sub (ν + α - 2) (ν + α₀ - 2)
  rw [show ν + α - 2 - (ν + α₀ - 2) = α - α₀ by ring] at h2
  constructor <;> linarith

/-- `α ↦ ∑ₗ Aₗ(α) tˡ`, `|t| < 1`, is continuous. -/
theorem continuousAt_realPowerSeries_generalizedPowerCoeff (ν : ℝ) {t : ℝ} (ht : |t| < 1) (α₀ : ℝ) :
    ContinuousAt (fun α => realPowerSeries (generalizedPowerCoeff α ν) t) α₀ :=
  continuousAt_realPowerSeries_param (continuous_generalizedPowerCoeff ν)
    (absSummableOnUnit_generalizedPowerCoeff (-(|α₀| + 1)) (2 + (|α₀| + 1) - (|ν + α₀ - 2| + 1)) |t|
      (abs_nonneg _) ht) fun α hα l => mul_le_mul_of_nonneg_right
        (abs_generalizedPowerCoeff_le (abs_le_of_abs_sub_lt (ν := ν) hα).1
          (abs_le_of_abs_sub_lt hα).2 l)
        (by positivity)

theorem continuousAt_realPowerSeries_generalizedPowerCoeffB (ν : ℝ) {t : ℝ} (ht : |t| < 1)
    (α₀ : ℝ) :
    ContinuousAt (fun α => realPowerSeries (generalizedPowerCoeffB α ν) t) α₀ :=
  continuousAt_realPowerSeries_param (continuous_generalizedPowerCoeffB ν)
    ((absSummableOnUnit_generalizedPowerCoeff (-(|α₀| + 1))
        (2 + (|α₀| + 1) - (|ν + α₀ - 2| + 1)) |t|
      (abs_nonneg _) ht).mul_left (|α₀| + 1 + 1)) fun α hα l =>
        (mul_le_mul_of_nonneg_right (abs_generalizedPowerCoeffB_le_majorant
          (abs_le_of_abs_sub_lt (ν := ν) hα).1 (abs_le_of_abs_sub_lt hα).2 l)
          (by positivity)).trans_eq (mul_assoc _ _ _)

theorem continuousAt_realPowerSeries_generalizedPowerCoeffC (ν : ℝ) {t : ℝ} (ht : |t| < 1)
    (α₀ : ℝ) :
    ContinuousAt (fun α => realPowerSeries (generalizedPowerCoeffC α ν) t) α₀ :=
  continuousAt_realPowerSeries_param (continuous_generalizedPowerCoeffC ν)
    ((absSummableOnUnit_generalizedPowerCoeff (-(|α₀| + 1))
        (2 + (|α₀| + 1) - (|ν + α₀ - 2| + 1)) |t|
      (abs_nonneg _) ht).mul_left (|ν + α₀ - 2| + 1 + 1)) fun α hα l =>
        (mul_le_mul_of_nonneg_right (abs_generalizedPowerCoeffC_le_majorant
          (abs_le_of_abs_sub_lt (ν := ν) hα).1 (abs_le_of_abs_sub_lt hα).2 l)
          (by positivity)).trans_eq (mul_assoc _ _ _)

theorem continuousAt_rpow_half_sub {s : ℝ} (hs : 0 < s) (c α₀ : ℝ) :
    ContinuousAt (fun α : ℝ => s ^ (α / 2 - c)) α₀ :=
  (Real.continuousAt_const_rpow hs.ne').comp (f := fun α : ℝ => α / 2 - c)
    ((continuousAt_id.div_const 2).sub continuousAt_const)

theorem continuousAt_generalizedPowerA (ν : ℝ) {q : ℝ × ℝ} (hq : q ∈ generalizedPowerDomain)
    (α₀ : ℝ) :
    ContinuousAt (fun α => generalizedPowerA α ν q) α₀ := by
  have h1 : ContinuousAt (fun α : ℝ => q.2 ^ (α / 2)) α₀ := by
    simpa only [sub_zero] using continuousAt_rpow_half_sub hq.1 0 α₀
  exact h1.mul
    (continuousAt_realPowerSeries_generalizedPowerCoeff ν
        (abs_div_lt_one_of_mem_generalizedPowerDomain hq) α₀)

theorem continuousAt_generalizedPowerB (ν : ℝ) {q : ℝ × ℝ} (hq : q ∈ generalizedPowerDomain)
    (α₀ : ℝ) :
    ContinuousAt (fun α => generalizedPowerB α ν q) α₀ :=
  (continuousAt_const.mul (continuousAt_rpow_half_sub hq.1 1 α₀)).mul
    (continuousAt_realPowerSeries_generalizedPowerCoeffB ν
        (abs_div_lt_one_of_mem_generalizedPowerDomain hq) α₀)

theorem continuousAt_generalizedPowerOuterA (ν : ℝ) {q : ℝ × ℝ} (hq : q ∈ generalizedPowerDomain)
    (α₀ : ℝ) :
    ContinuousAt (fun α => generalizedPowerOuterA α ν q) α₀ := by
  have h1 : ContinuousAt (fun α : ℝ => q.2 ^ (α / 2)) α₀ := by
    simpa only [sub_zero] using continuousAt_rpow_half_sub hq.1 0 α₀
  exact (continuousAt_const.mul h1).mul
    (continuousAt_realPowerSeries_generalizedPowerCoeffC ν
        (abs_div_lt_one_of_mem_generalizedPowerDomain hq) α₀)

/-- **The inner generalized power is continuous in its exponent**, in coordinates, at every point
of `{|x₀| < |x|}`. -/
theorem continuousAt_innerGeneralizedPower_exponent (k : ℕ) (M : CliffordPolynomial n)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n generalizedPowerDomain) (β₀ : ℝ) :
    ContinuousAt (fun β => 𝔈 (innerGeneralizedPower β k M p)) β₀ := by
  simp only [innerGeneralizedPower, smoothAxialMul_apply, map_add, map_smul]
  exact ((continuousAt_generalizedPowerA _ hp β₀).smul continuousAt_const).add
    ((continuousAt_generalizedPowerB _ hp β₀).smul continuousAt_const)

/-- **The outer generalized power is continuous in its exponent**, in coordinates. -/
theorem continuousAt_outerGeneralizedPower_exponent (k : ℕ) (M : CliffordPolynomial n)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n generalizedPowerDomain) (β₀ : ℝ) :
    ContinuousAt (fun β => 𝔈 (outerGeneralizedPower β k M p)) β₀ := by
  simp only [outerGeneralizedPower, smoothAxialMul_apply, map_add, map_smul]
  exact ((continuousAt_generalizedPowerOuterA _ hp β₀).smul continuousAt_const).add
    ((continuousAt_generalizedPowerA _ hp β₀).smul continuousAt_const)

/-! ## The plane-wave integrals are continuous in the exponent -/

/-- The plane-wave integral in coordinates: `∫ (Re f) h − (Im f) ω h dσ`. -/
theorem planeWaveIntegral_coord_eq (f : ℂ → ℂ) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    (p : ℝ × EuclideanPoint n) :
    𝔈 (planeWaveIntegral n f h p) = ∫ ω, ((f (planeWaveCoord ω p)).re • h ω -
      (f (planeWaveCoord ω p)).im • sphereMulWeight h ω) ∂sphereMeasure n := by
  rw [planeWaveIntegral, sphereIntegral, LinearEquiv.apply_symm_apply]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [sphereCoordinates]
  set e := CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (η : _))
  have hw : (𝔈).symm (sphereMulWeight h η) = e * (𝔈).symm (h η) := by
    simp [sphereMulWeight, cliffordMulCoord_apply_coords, spherePoint, e]
  have hw' : 𝔈 (e * (𝔈).symm (h η)) = sphereMulWeight h η := by
    rw [← hw, LinearEquiv.apply_symm_apply]
  rw [planeWaveHom_apply, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_mul_assoc, map_sub, map_smul, map_smul, LinearEquiv.apply_symm_apply, hw']

/-- **The plane-wave integrals of `z^α` are continuous in `α`** off `x₀ = 0`, in coordinates. -/
theorem continuous_planeWaveIntegral_cpow_exponent
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0) :
    Continuous fun α : ℝ => 𝔈 (planeWaveIntegral n (fun z => z ^ (α : ℂ)) h p) := by
  simp only [planeWaveIntegral_coord_eq]
  have hslit : ∀ η : unitSphere n, planeWaveCoord η p ∈ slitPlane := fun η => Or.inr (by
    rw [planeWaveCoord_apply]
    simpa using hp)
  have hc : Continuous fun η : unitSphere n => planeWaveCoord η p :=
    (continuous_planeWaveCoord (n := n)).comp
      (f := fun η : unitSphere n => ((p, η) : (ℝ × EuclideanPoint n) × unitSphere n))
      (continuous_const.prodMk continuous_id)
  have hc2 : Continuous fun q : ℝ × unitSphere n => planeWaveCoord q.2 p := hc.comp continuous_snd
  have hw : Continuous fun q : ℝ × unitSphere n => planeWaveCoord q.2 p ^ ((q.1 : ℝ) : ℂ) :=
    Continuous.cpow hc2 (Complex.continuous_ofReal.comp continuous_fst) fun q => hslit q.2
  have hF : Continuous (Function.uncurry fun (α : ℝ) (ω : unitSphere n) =>
      (planeWaveCoord ω p ^ (α : ℂ)).re • h ω -
        (planeWaveCoord ω p ^ (α : ℂ)).im • sphereMulWeight h ω) :=
    ((Complex.continuous_re.comp hw).smul (h.continuous.comp continuous_snd)).sub
      ((Complex.continuous_im.comp hw).smul ((sphereMulWeight h).continuous.comp continuous_snd))
  simpa [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := sphereMeasure n) hF isCompact_univ

theorem continuous_planeWaveConstRe (n j : ℕ) : Continuous (planeWaveConstRe n j) := by
  have h : planeWaveConstRe n j = fun α : ℝ => (planeWaveConstReEntire n j α).re := by
    funext α
    rw [planeWaveConstReEntire_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    ((differentiable_planeWaveConstReEntire n j).continuous.comp Complex.continuous_ofReal)

theorem continuous_planeWaveConstIm (n j : ℕ) : Continuous (planeWaveConstIm n j) := by
  have h : planeWaveConstIm n j = fun α : ℝ => (planeWaveConstImEntire n j α).re := by
    funext α
    rw [planeWaveConstImEntire_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    ((differentiable_planeWaveConstImEntire n j).continuous.comp Complex.continuous_ofReal)

/-- Functions continuous at `a` that agree on `(a, b)` agree at `a`. -/
theorem eq_of_continuousAt_of_eqOn_Ioo {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : EqOn f g (Ioo a b)) : f a = g a := by
  have hf' : Tendsto f (𝓝[>] a) (𝓝 (f a)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have hg' : Tendsto g (𝓝[>] a) (𝓝 (g a)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hf'.congr' (eventually_of_mem (Ioo_mem_nhdsGT hab) h)) hg'

/-! ## (4.11) for every real exponent -/

section Rep

variable {k : ℕ} {M : CliffordPolynomial n} {U : Set (ℝ × EuclideanPoint n)}

/-- **From `C_{α+1}` to `S_α`**: (4.11) at `α + 1` against `Pₖ` on an open `U ⊆ {|x₀| < |x|}` off
`x₀ = 0` gives (4.11) at `α` against `ω Pₖ`, `α ≠ −1`, through `D C_{α+1} = (α + 1) S_α`
[DSS92, III.4.3, Theorem 4.3.3, (4.16), p. 343]: `(α + 1) a' = (α + 1 − k) a`,
`(α + 1) b' = (n + k + α) b`. -/
theorem planeWaveRep_sphereMulWeight_of_succ (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hU : IsOpen U)
    (hUc : U ⊆ axialDomain n generalizedPowerDomain) (hU0 : ∀ p ∈ U, p.1 ≠ 0) {α : ℝ}
        (hα : α + 1 ≠ 0)
    {a b a' b' : ℝ} (ha : (α + 1) * a' = (α + 1 - k) * a) (hb : (α + 1) * b' = (n + k + α) * b)
    (hrep : EqOn (planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ)) (sphereRestrictCoord n M))
      (fun p => a • innerGeneralizedPower (α + 1 - k) k M p - b •
          outerGeneralizedPower (α + 1 - k - 1) k M p) U) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => a' • outerGeneralizedPower (α - k - 1) k M p + b' •
          innerGeneralizedPower (α - k) k M p) U := by
  intro p hp
  set h := sphereRestrictCoord n M
  have hpO := hUc hp
  have hO : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  have hI := smoothCKMonogenicOnNhd_innerGeneralizedPower (α + 1 - k) hM
  have hOu := smoothCKMonogenicOnNhd_outerGeneralizedPower (α + 1 - k - 1) hM
  have hG := (hI.const_smul hO a).sub hO (hOu.const_smul hO b)
  have hcast : ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 := by push_cast; ring
  have hD := smoothCKSpatialDirac_planeWaveIntegral_cpow α h (hU0 p hp)
  have hS : planeWaveIntegral n (fun z => -I * z ^ (α : ℂ)) h p =
      planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight h) p :=
    congrFun (planeWaveIntegral_neg_I_mul (fun w : ℂ => w ^ (α : ℂ)) h) p
  have hev : planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ)) h =ᶠ[𝓝 p] fun q =>
      a • innerGeneralizedPower (α + 1 - k) k M q - b •
          outerGeneralizedPower (α + 1 - k - 1) k M q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hrep hq
  rw [← hcast, smoothCKSpatialDirac_congr_of_eventuallyEq hev,
    smoothCKSpatialDirac_eq_neg_of_smoothCKMonogenicAt (hG p hpO),
    smoothCKTimeDerivative_smul_sub_smul (hI p hpO) (hOu p hpO),
    eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn _ hM hpO,
    eqOn_smoothCKTimeDerivative_outerGeneralizedPower hn _ hM hpO, hS] at hD
  have e1 : α + 1 - (k : ℝ) - 2 = α - k - 1 := by ring
  have e2 : α + 1 - (k : ℝ) - 1 = α - k := by ring
  simp only [e1, e2] at hD
  have ha' : a' = (α + 1)⁻¹ * ((α + 1 - k) * a) := by
    rw [← ha, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hb' : b' = (α + 1)⁻¹ * ((n + k + α) * b) := by
    rw [← hb, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hP : planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight h) p =
      (α + 1)⁻¹ • ((α + 1) • planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight h) p) := by
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [hP, ← hD, ha', hb']
  module

/-- **From `S_{α+1}` to `C_α`**: through `D S_{α+1} = −(α + 1) C_α` [DSS92, III.4.3,
Theorem 4.3.3, (4.16), p. 343]: `(α + 1) a' = (n + k + α) a₂`, `(α + 1) b' = (α + 1 − k) b₂`. -/
theorem planeWaveRep_of_succ (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hU : IsOpen U)
    (hUc : U ⊆ axialDomain n generalizedPowerDomain) (hU0 : ∀ p ∈ U, p.1 ≠ 0) {α : ℝ}
        (hα : α + 1 ≠ 0)
    {a₂ b₂ a' b' : ℝ} (ha : (α + 1) * a' = (n + k + α) * a₂)
    (hb : (α + 1) * b' = (α + 1 - k) * b₂)
    (hrep : EqOn (planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ))
        (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => a₂ • outerGeneralizedPower (α + 1 - k - 1) k M p + b₂ •
          innerGeneralizedPower (α + 1 - k) k M p)
      U) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => a' • innerGeneralizedPower (α - k) k M p - b' •
          outerGeneralizedPower (α - k - 1) k M p) U := by
  intro p hp
  set h := sphereRestrictCoord n M
  have hpO := hUc hp
  have hO : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  have hOu := smoothCKMonogenicOnNhd_outerGeneralizedPower (α + 1 - k - 1) hM
  have hI := smoothCKMonogenicOnNhd_innerGeneralizedPower (α + 1 - k) hM
  have hG := (hOu.const_smul hO a₂).sub hO (hI.const_smul hO (-b₂))
  have hcast : ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 := by push_cast; ring
  have hD := smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight α h (hU0 p hp)
  have hev : planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ)) (sphereMulWeight h)
      =ᶠ[𝓝 p] fun q =>
        a₂ • outerGeneralizedPower (α + 1 - k - 1) k M q - (-b₂) •
            innerGeneralizedPower (α + 1 - k) k M q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [hrep hq, neg_smul, sub_neg_eq_add]
  rw [← hcast, smoothCKSpatialDirac_congr_of_eventuallyEq hev,
    smoothCKSpatialDirac_eq_neg_of_smoothCKMonogenicAt (hG p hpO),
    smoothCKTimeDerivative_smul_sub_smul (hOu p hpO) (hI p hpO),
    eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn _ hM hpO,
    eqOn_smoothCKTimeDerivative_outerGeneralizedPower hn _ hM hpO] at hD
  have e1 : α + 1 - (k : ℝ) - 2 = α - k - 1 := by ring
  have e2 : α + 1 - (k : ℝ) - 1 = α - k := by ring
  simp only [e1, e2] at hD
  have ha' : a' = (α + 1)⁻¹ * ((n + k + α) * a₂) := by
    rw [← ha, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hb' : b' = (α + 1)⁻¹ * ((α + 1 - k) * b₂) := by
    rw [← hb, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hP : planeWaveIntegral n (fun z => z ^ (α : ℂ)) h p =
      -((α + 1)⁻¹ • -((α + 1) • planeWaveIntegral n (fun z => z ^ (α : ℂ)) h p)) := by
    rw [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [hP, ← hD, ha', hb']
  module

/-- (4.11) at `α` with the entire constants, sign `ε`, against `Pₖ`. -/
def PlaneWaveRepC (n k : ℕ) (M : CliffordPolynomial n) (U : Set (ℝ × EuclideanPoint n))
    (ε α : ℝ) : Prop :=
  EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
    (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n k α) •
        innerGeneralizedPower (α - k) k M p -
      (ε * ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) α)) •
        outerGeneralizedPower (α - k - 1) k M p) U

/-- (4.11) at `α` with the entire constants, sign `ε`, against `ω Pₖ`. -/
def PlaneWaveRepS (n k : ℕ) (M : CliffordPolynomial n) (U : Set (ℝ × EuclideanPoint n))
    (ε α : ℝ) : Prop :=
  EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
    (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n (k + 1) α) •
        outerGeneralizedPower (α - k - 1) k M p +
      (ε * ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k α)) •
        innerGeneralizedPower (α - k) k M p) U

/-- **(4.11) at `α = −1`**, by continuity in `α` from `−1 < α < 0`. -/
theorem planeWaveRep_neg_one (hUc : U ⊆ axialDomain n generalizedPowerDomain)
    (hU0 : ∀ p ∈ U, p.1 ≠ 0)
    (ε : ℝ) (hbase : ∀ α ∈ Ioo (-1 : ℝ) 0, PlaneWaveRepC n k M U ε α ∧ PlaneWaveRepS n k M U ε α) :
    PlaneWaveRepC n k M U ε (-1) ∧ PlaneWaveRepS n k M U ε (-1) := by
  set σ' := (sphereMeasure (n - 1)).real univ
  have hRe : ∀ j, Continuous fun α => σ' * planeWaveConstRe n j α := fun j =>
    continuous_const.mul (continuous_planeWaveConstRe n j)
  have hIm : ∀ j, Continuous fun α => ε * (σ' * planeWaveConstIm n j α) := fun j =>
    continuous_const.mul (continuous_const.mul (continuous_planeWaveConstIm n j))
  have hIn : ∀ p ∈ U, ContinuousAt (fun α : ℝ => 𝔈 (innerGeneralizedPower (α - k) k M p)) (-1) :=
    fun p hp => (continuousAt_innerGeneralizedPower_exponent k M (hUc hp) _).comp
      (continuousAt_id.sub continuousAt_const)
  have hOut : ∀ p ∈ U, ContinuousAt (fun α : ℝ => 𝔈
      (outerGeneralizedPower (α - k - 1) k M p)) (-1) :=
    fun p hp => (continuousAt_outerGeneralizedPower_exponent k M (hUc hp) _).comp
      ((continuousAt_id.sub continuousAt_const).sub continuousAt_const)
  constructor
  · intro p hp
    apply (𝔈).injective
    refine eq_of_continuousAt_of_eqOn_Ioo (show (-1 : ℝ) < 0 by norm_num)
      (f := fun α : ℝ => 𝔈 (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M) p))
      (g := fun α : ℝ => 𝔈 ((σ' * planeWaveConstRe n k α) • innerGeneralizedPower (α - k) k M p -
        (ε * (σ' * planeWaveConstIm n (k + 1) α)) • outerGeneralizedPower (α - k - 1) k M p))
      (continuous_planeWaveIntegral_cpow_exponent _ (hU0 p hp)).continuousAt ?_
      fun α hα => congrArg 𝔈 ((hbase α hα).1 hp)
    simp only [map_sub, map_smul]
    exact (((hRe k).continuousAt).smul (hIn p hp)).sub (((hIm (k + 1)).continuousAt).smul
      (hOut p hp))
  · intro p hp
    apply (𝔈).injective
    refine eq_of_continuousAt_of_eqOn_Ioo (show (-1 : ℝ) < 0 by norm_num)
      (f := fun α : ℝ => 𝔈 (planeWaveIntegral n (fun z => z ^ (α : ℂ))
        (sphereMulWeight (sphereRestrictCoord n M)) p))
      (g := fun α : ℝ => 𝔈 ((σ' * planeWaveConstRe n (k + 1) α) •
          outerGeneralizedPower (α - k - 1) k M p +
        (ε * (σ' * planeWaveConstIm n k α)) • innerGeneralizedPower (α - k) k M p))
      (continuous_planeWaveIntegral_cpow_exponent _ (hU0 p hp)).continuousAt ?_
      fun α hα => congrArg 𝔈 ((hbase α hα).2 hp)
    simp only [map_add, map_smul]
    exact (((hRe (k + 1)).continuousAt).smul (hOut p hp)).add (((hIm k).continuousAt).smul
      (hIn p hp))

/-- **(4.11) for every real `α`** from (4.11) for `α > −1`, on an open `U ⊆ {|x₀| < |x|}` off
`x₀ = 0`, sign `ε`. -/
theorem planeWaveRep_of_gt_neg_one (hn : 2 ≤ n) (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hU : IsOpen U) (hUc : U ⊆ axialDomain n generalizedPowerDomain)
        (hU0 : ∀ p ∈ U, p.1 ≠ 0) (ε : ℝ)
    (hbase : ∀ α : ℝ, -1 < α → PlaneWaveRepC n k M U ε α ∧ PlaneWaveRepS n k M U ε α)
    (α : ℝ) : PlaneWaveRepC n k M U ε α ∧ PlaneWaveRepS n k M U ε α := by
  set σ' := (sphereMeasure (n - 1)).real univ
  have hlim := planeWaveRep_neg_one hUc hU0 ε fun α hα => hbase α hα.1
  have key : ∀ N : ℕ, ∀ α : ℝ, -1 - (N : ℝ) < α →
      PlaneWaveRepC n k M U ε α ∧ PlaneWaveRepS n k M U ε α := by
    intro N
    induction N with
    | zero => intro α hα; exact hbase α (by simpa using hα)
    | succ N ih =>
      intro α hα
      by_cases h : -1 - (N : ℝ) < α
      · exact ih α h
      by_cases h1 : α = -1
      · rw [h1]; exact hlim
      have hα1 : α + 1 ≠ 0 := fun h0 => h1 (by linarith)
      have hrep := ih (α + 1) (by push_cast at hα; linarith)
      constructor
      · refine planeWaveRep_of_succ hn hM hU hUc hU0 hα1 ?_ ?_ hrep.2
        · linear_combination σ' * planeWaveConstRe_succ_add_one n k α
        · linear_combination ε * σ' * planeWaveConstIm_succ n k α
      · refine planeWaveRep_sphereMulWeight_of_succ hn hM hU hUc hU0 hα1 ?_ ?_ hrep.1
        · linear_combination σ' * planeWaveConstRe_succ n k α
        · linear_combination ε * σ' * planeWaveConstIm_succ_add_one n k α
  obtain ⟨N, hN⟩ := exists_nat_gt (-1 - α)
  exact key N α (by linarith)

theorem isOpen_generalizedPowerDomain_inter_neg :
    IsOpen (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | p.1 < 0}) :=
  (isOpen_axialDomain isOpen_generalizedPowerDomain).inter
      (isOpen_lt continuous_fst continuous_const)

/-- **(4.11) for every real `α`, upper signs** [DSS92, III.4.3, (4.11), p. 341], `n ≥ 2`, on
`{0 < x₀ < |x|}`: `C_α(Pₖ) = σ C_k(α) CK(|x|^{α−k} Pₖ) − σ S_{k+1}(α) CK(x |x|^{α−k−1} Pₖ)` and
`S_α(Pₖ) = σ C_{k+1}(α) CK(x |x|^{α−k−1} Pₖ) + σ S_k(α) CK(|x|^{α−k} Pₖ)`, with the entire
constants. -/
theorem eqOn_planeWaveIntegral_cpow_planeWaveConst (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (α : ℝ) :
    PlaneWaveRepC n k M (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1}) 1 α ∧
      PlaneWaveRepS n k M (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1}) 1 α := by
  refine planeWaveRep_of_gt_neg_one hn hM isOpen_generalizedPowerDomain_inter_pos inter_subset_left
    (fun p hp => ne_of_gt hp.2) 1 (fun β hβ => ⟨fun p hp => ?_, fun p hp => ?_⟩) α
  · rw [eqOn_planeWaveIntegral_cpow_generalizedPower_of_gt_neg_one hn hβ hM hp,
      funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe hn k hβ,
      funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm hn (k + 1) hβ, one_mul]
  · rw [eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_gt_neg_one hn hβ hM hp,
      funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe hn (k + 1) hβ,
      funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm hn k hβ, one_mul]

/-- **(4.11) for every real `α`, lower signs** [DSS92, III.4.3, (4.11), p. 341], `n ≥ 2`, on
`{0 < −x₀ < |x|}`: `C_α(Pₖ) = σ C_k(α) CK(|x|^{α−k} Pₖ) + σ S_{k+1}(α) CK(x |x|^{α−k−1} Pₖ)` and
`S_α(Pₖ) = σ C_{k+1}(α) CK(x |x|^{α−k−1} Pₖ) − σ S_k(α) CK(|x|^{α−k} Pₖ)`. -/
theorem eqOn_planeWaveIntegral_cpow_planeWaveConst_neg (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (α : ℝ) :
    PlaneWaveRepC n k M (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0}) (-1) α ∧
      PlaneWaveRepS n k M (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0}) (-1) α := by
  refine planeWaveRep_of_gt_neg_one hn hM isOpen_generalizedPowerDomain_inter_neg inter_subset_left
    (fun p hp => ne_of_lt hp.2) (-1) (fun β hβ => ⟨fun p hp => ?_, fun p hp => ?_⟩) α
  · rw [eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_gt_neg_one hn hβ hM hp,
      funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe hn k hβ,
      funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm hn (k + 1) hβ]
    dsimp only
    module
  · rw [eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_gt_neg_one hn hβ hM hp,
      funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe hn (k + 1) hβ,
      funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm hn k hβ]
    dsimp only
    module

end Rep

/-! ## Theorem 4.3.8 -/

section Theorem438

variable {k : ℕ} {M : CliffordPolynomial n}

/-- `z^{−ℓ}` as the principal power at the real exponent `−ℓ`. -/
theorem zpow_neg_eq_cpow (l : ℕ) :
    (fun z : ℂ => z ^ (-(l : ℤ))) = fun z => z ^ ((-(l : ℝ) : ℝ) : ℂ) := by
  funext z
  rw [← Complex.cpow_intCast]
  push_cast
  rfl

/-- The half space `{±x₀ > 0}` is open and preconnected, and the cone part is a neighbourhood of
`(±1/2, e₀)`. -/
theorem isPreconnected_fst_mem {s : Set ℝ} (hs : IsPreconnected s) :
    IsPreconnected {p : ℝ × EuclideanPoint n | p.1 ∈ s} := by
  have h := hs.prod (isPreconnected_univ (α := EuclideanPoint n))
  convert h using 1
  ext p
  simp

/-- **Identity theorem from the cone to the half space** `{x₀ ∈ s}`, `s` an open interval
containing `t`, `t² < 1`: functions monogenic on `{x₀ ∈ s}` agreeing on its cone part agree. -/
theorem eqOn_fst_mem_of_eqOn_cone (hn : 2 ≤ n) {s : Set ℝ} (hso : IsOpen s)
    (hsc : IsPreconnected s) {t : ℝ} (ht : t ∈ s) (ht1 : t ^ 2 < 1)
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F {p | p.1 ∈ s}) (hG : SmoothCKMonogenicOnNhd G {p | p.1 ∈ s})
    (h : EqOn F G (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ s})) :
    EqOn F G {p | p.1 ∈ s} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p.1 ∈ s} := hso.preimage continuous_fst
  have hU : IsOpen (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | p.1 ∈ s}) :=
    (isOpen_axialDomain isOpen_generalizedPowerDomain).inter hΩ
  have hp₀ : ((t, (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint n)) : ℝ × EuclideanPoint n) ∈
      axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ s} :=
    ⟨mem_generalizedPowerDomain_halfSpace (by omega) t ht1, ht⟩
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hΩ (isPreconnected_fst_mem hsc)
    hF hG hp₀.2 (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) h)

/-- The continuation `Q = −J[(−1)ˢ CK(x^{2s} Pₖ)]` of `CK(x |x|^{−n−1−2s−2k} Pₖ)`. -/
def planeWaveOuterNeg (n s : ℕ) (M : CliffordPolynomial n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => -ckInversion (fun q => ((-1 : ℝ) ^ s) •
    ckRealize n (ckExtension (polynomialPositionPower (2 * s) M)) (-q)) p

/-- The continuation `P = J[(−1)ˢ CK(x^{2s+1} Pₖ)]` of `CK(|x|^{−n−1−2s−2k} Pₖ)`. -/
def planeWaveInnerNeg (n s : ℕ) (M : CliffordPolynomial n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  ckInversion fun q => ((-1 : ℝ) ^ s) •
    ckRealize n (ckExtension (polynomialPositionPower (2 * s + 1) M)) (-q)

theorem fst_mem_subset_ne_zero {s : Set ℝ} (hs : (0 : ℝ) ∉ s) :
    {p : ℝ × EuclideanPoint n | p.1 ∈ s} ⊆ {p | p ≠ 0} := fun p hp h0 => hs (by
  rw [h0] at hp; exact hp)

theorem fst_mem_subset_fst_ne_zero {s : Set ℝ} (hs : (0 : ℝ) ∉ s) :
    {p : ℝ × EuclideanPoint n | p.1 ∈ s} ⊆ {p | p.1 ≠ 0} := fun p hp h0 => hs (by
  rw [← h0]; exact hp)

/-- The plane-wave integral of `z^{−ℓ}` against `h`, extended from the cone part of a half space
`{x₀ ∈ s}` to all of it, given a representation `c • F` there with `F` monogenic off `0`. -/
theorem eqOn_planeWaveIntegral_halfSpace (hn : 2 ≤ n) {s : Set ℝ} (hso : IsOpen s)
    (hsc : IsPreconnected s) (hs0 : (0 : ℝ) ∉ s) {t : ℝ} (ht : t ∈ s) (ht1 : t ^ 2 < 1)
    (l : ℕ) (h : C(unitSphere n, EuclideanCliffordCoordinates n)) (c : ℝ)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F {p | p ≠ 0})
    (heq : EqOn (planeWaveIntegral n (fun z => z ^ ((-(l : ℝ) : ℝ) : ℂ)) h) (fun p => c • F p)
      (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ s})) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) h) (fun p => c • F p) {p | p.1 ∈ s} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p.1 ∈ s} := hso.preimage continuous_fst
  rw [zpow_neg_eq_cpow]
  exact eqOn_fst_mem_of_eqOn_cone hn hso hsc ht ht1
    ((smoothCKMonogenicOnNhd_planeWaveIntegral_cpow _ h).mono (fst_mem_subset_fst_ne_zero hs0))
    ((hF.mono (fst_mem_subset_ne_zero hs0)).const_smul hΩ c) heq

/-- The sign-`ε` statement on a half space. -/
theorem planeWaveRep_zpow_neg (hn : 2 ≤ n) (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) {ε : ℝ} {I : Set ℝ}
    (hrep : ∀ α : ℝ, PlaneWaveRepC n k M (axialDomain n generalizedPowerDomain ∩
        {p | p.1 ∈ I}) ε α ∧
      PlaneWaveRepS n k M (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ I}) ε α) :
    EqOn (planeWaveIntegral n (fun z => z ^ ((-(l : ℝ) : ℝ) : ℂ)) (sphereRestrictCoord n M))
        (fun p => (-(ε * ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) (-l)))) •
          planeWaveOuterNeg n s M p) (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ I}) ∧
      EqOn (planeWaveIntegral n (fun z => z ^ ((-(l : ℝ) : ℝ) : ℂ))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n (k + 1) (-l)) •
          planeWaveOuterNeg n s M p) (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ I}) ∧
      EqOn (planeWaveIntegral n (fun z => z ^ ((-(l + 1 : ℕ) : ℝ) : ℂ)) (sphereRestrictCoord n M))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n k (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s M p) (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ I}) ∧
      EqOn (planeWaveIntegral n (fun z => z ^ ((-(l + 1 : ℕ) : ℝ) : ℂ))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => (ε * ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k (-(l + 1 : ℕ)))) •
          planeWaveInnerNeg n s M p) (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ I}) := by
  have hO := (eqOn_outerGeneralizedPower_neg_two_mul hn s hM).2
  have hI := (eqOn_innerGeneralizedPower_neg_two_mul hn s hM).2
  have eO : -(l : ℝ) - k - 1 = -((n : ℝ) + 1) - 2 * s - 2 * k := by rw [hl]; push_cast; ring
  have eI : -((l + 1 : ℕ) : ℝ) - k = -((n : ℝ) + 1) - 2 * s - 2 * k := by rw [hl]; push_cast; ring
  have hK0 : planeWaveConstK n k (-(l : ℝ)) = 0 := by
    have := planeWaveConstK_neg_eq_zero n k s
    rwa [show -((k : ℝ) + n + 2 * s) = -(l : ℝ) by rw [hl]; push_cast; ring] at this
  have hK1 : planeWaveConstK n (k + 1) (-((l + 1 : ℕ) : ℝ)) = 0 := by
    have := planeWaveConstK_neg_eq_zero n (k + 1) s
    rwa [show -(((k + 1 : ℕ) : ℝ) + n + 2 * s) = -((l + 1 : ℕ) : ℝ) by
      rw [hl]; push_cast; ring] at this
  obtain ⟨hC, hS⟩ := hrep (-(l : ℝ))
  obtain ⟨hC1, hS1⟩ := hrep (-((l + 1 : ℕ) : ℝ))
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hC hp]
    simp only [planeWaveConstRe, hK0, mul_zero, zero_smul, zero_sub, eO]
    rw [← hO hp.1, neg_smul]
    rfl
  · rw [hS hp]
    simp only [planeWaveConstIm, hK0, mul_zero, zero_smul, add_zero, eO]
    rw [← hO hp.1]
    rfl
  · rw [hC1 hp]
    simp only [planeWaveConstIm, hK1, mul_zero, zero_smul, sub_zero, eI]
    rw [← hI hp.1]
    rfl
  · rw [hS1 hp]
    simp only [planeWaveConstRe, hK1, mul_zero, zero_smul, zero_add, eI]
    rw [← hI hp.1]
    rfl

/-- **Theorem 4.3.8, `C_{−ℓ}`** [DSS92, III.4.3, Theorem 4.3.8 (i), pp. 346–347], `n ≥ 2`,
`ℓ = k + n + 2s`: on the half spaces `±x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−ℓ}) Pₖ dσ = ∓σ S_{k+1}(−ℓ) Q`, `Q = −J[(−1)ˢ CK(x^{2s} Pₖ)]` the
continuation of `CK(x |x|^{−ℓ−k−1} Pₖ)` (the source's `q_{−ℓ,k,m} Pₖ(ξ)`; `S_{k+1}` here its
`S_k`). -/
theorem planeWaveIntegral_zpow_neg_eq (hn : 2 ≤ n) (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereRestrictCoord n M))
        (fun p => (-((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) (-l))) •
          planeWaveOuterNeg n s M p) {p | 0 < p.1} ∧
      EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereRestrictCoord n M))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) (-l)) •
          planeWaveOuterNeg n s M p) {p | p.1 < 0} := by
  have hQ := (eqOn_outerGeneralizedPower_neg_two_mul hn s hM).1
  constructor
  · have h := (planeWaveRep_zpow_neg (I := Ioi 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst hn hM)).1
    simp only [one_mul] at h
    exact eqOn_planeWaveIntegral_halfSpace hn isOpen_Ioi isPreconnected_Ioi (by simp)
      (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) l _ _ hQ h
  · have h := (planeWaveRep_zpow_neg (I := Iio 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst_neg hn hM)).1
    simp only [neg_one_mul, neg_neg] at h
    exact eqOn_planeWaveIntegral_halfSpace hn isOpen_Iio isPreconnected_Iio (by simp)
      (show (-1 / 2 : ℝ) ∈ Iio 0 by norm_num) (by norm_num) l _ _ hQ h

/-- **Theorem 4.3.8, `S_{−ℓ}`** [DSS92, III.4.3, Theorem 4.3.8 (ii), p. 347], `n ≥ 2`,
`ℓ = k + n + 2s`: on both half spaces, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−ℓ}) ω Pₖ dσ = σ C_{k+1}(−ℓ) Q`. -/
theorem planeWaveIntegral_zpow_neg_sphereMulWeight_eq (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n (k + 1) (-l)) •
          planeWaveOuterNeg n s M p) {p | p.1 ≠ 0} := by
  have hQ := (eqOn_outerGeneralizedPower_neg_two_mul hn s hM).1
  have hpos := eqOn_planeWaveIntegral_halfSpace hn isOpen_Ioi isPreconnected_Ioi (by simp)
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) l _ _ hQ
    (planeWaveRep_zpow_neg (I := Ioi 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst hn hM)).2.1
  have hneg := eqOn_planeWaveIntegral_halfSpace hn isOpen_Iio isPreconnected_Iio (by simp)
    (show (-1 / 2 : ℝ) ∈ Iio 0 by norm_num) (by norm_num) l _ _ hQ
    (planeWaveRep_zpow_neg (I := Iio 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst_neg hn hM)).2.1
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp) with h | h
  · exact hneg (show p.1 ∈ Iio 0 from h)
  · exact hpos (show p.1 ∈ Ioi 0 from h)

/-- **Theorem 4.3.8, `C_{−ℓ−1}`** [DSS92, III.4.3, Theorem 4.3.8 (ii), p. 347], `n ≥ 2`,
`ℓ = k + n + 2s`: on both half spaces, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−ℓ−1}) Pₖ dσ = σ C_k(−ℓ−1) P`,
`P = J[(−1)ˢ CK(x^{2s+1} Pₖ)]` the continuation of `CK(|x|^{−ℓ−1−k} Pₖ)` (the source's
`p_{−ℓ−1,k,m} Pₖ(ξ)`). -/
theorem planeWaveIntegral_zpow_neg_succ_eq (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ))) (sphereRestrictCoord n M))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n k (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s M p) {p | p.1 ≠ 0} := by
  have hP := (eqOn_innerGeneralizedPower_neg_two_mul hn s hM).1
  have hpos := eqOn_planeWaveIntegral_halfSpace hn isOpen_Ioi isPreconnected_Ioi (by simp)
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (l + 1) _ _ hP
    (planeWaveRep_zpow_neg (I := Ioi 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst hn hM)).2.2.1
  have hneg := eqOn_planeWaveIntegral_halfSpace hn isOpen_Iio isPreconnected_Iio (by simp)
    (show (-1 / 2 : ℝ) ∈ Iio 0 by norm_num) (by norm_num) (l + 1) _ _ hP
    (planeWaveRep_zpow_neg (I := Iio 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst_neg hn hM)).2.2.1
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp) with h | h
  · exact hneg (show p.1 ∈ Iio 0 from h)
  · exact hpos (show p.1 ∈ Ioi 0 from h)

/-- **Theorem 4.3.8, `S_{−ℓ−1}`** [DSS92, III.4.3, Theorem 4.3.8 (i), p. 347], `n ≥ 2`,
`ℓ = k + n + 2s`: on the half spaces `±x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−ℓ−1}) ω Pₖ dσ = ±σ S_k(−ℓ−1) P` (`S_k` here the source's `S_{k−1}`); the
source prints no sign. -/
theorem planeWaveIntegral_zpow_neg_succ_sphereMulWeight_eq (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s M p) {p | 0 < p.1} ∧
      EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => (-((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k (-(l + 1 : ℕ)))) •
          planeWaveInnerNeg n s M p) {p | p.1 < 0} := by
  have hP := (eqOn_innerGeneralizedPower_neg_two_mul hn s hM).1
  constructor
  · have h := (planeWaveRep_zpow_neg (I := Ioi 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst hn hM)).2.2.2
    simp only [one_mul] at h
    exact eqOn_planeWaveIntegral_halfSpace hn isOpen_Ioi isPreconnected_Ioi (by simp)
      (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (l + 1) _ _ hP h
  · have h := (planeWaveRep_zpow_neg (I := Iio 0) hn hM s hl
      (eqOn_planeWaveIntegral_cpow_planeWaveConst_neg hn hM)).2.2.2
    simp only [neg_one_mul] at h
    exact eqOn_planeWaveIntegral_halfSpace hn isOpen_Iio isPreconnected_Iio (by simp)
      (show (-1 / 2 : ℝ) ∈ Iio 0 by norm_num) (by norm_num) (l + 1) _ _ hP h

end Theorem438

/-- `(−i)^{−(2j+1)} = (−1)ʲ i`. -/
theorem neg_I_zpow_neg_two_mul_add_one (j : ℕ) :
    (((-1 : ℝ) : ℂ) * I) ^ (-((2 * j + 1 : ℕ) : ℤ)) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * I := by
  have h : (((-1 : ℝ) : ℂ) * I) ^ (2 * j + 1) = (-1) ^ j * (-I) := by
    rw [pow_succ, pow_mul, show (((-1 : ℝ) : ℂ) * I) ^ 2 = -1 by push_cast; ring_nf; rw [I_sq]]
    push_cast; ring
  rw [zpow_neg, zpow_natCast, h, mul_inv, inv_neg, inv_I, neg_neg, ← inv_pow, inv_neg, inv_one]
  push_cast; ring

/-- **The printed Theorem 4.3.8 (i), `S^±_{−ℓ−1}`, fails** [DSS92, III.4.3, Theorem 4.3.8 (i),
p. 347; Som88, Theorem 3 (i), p. 111]: for `n ≥ 2` even, `P₀ = 1` and `ℓ = n + 2s`, the formula
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−ℓ−1}) ω dσ = σ S_0(−ℓ−1) P`, printed without the sign `±`, fails on
`x₀ < 0`: there the integral is `−σ S_0(−ℓ−1) P` (`planeWaveIntegral_zpow_neg_succ_sphereMulWeight_eq`),
and at `(−1, 0)` it is `(−1)^{ℓ/2} σ(S^{n−1}) ≠ 0` (`planeWaveIntegral_sphereMulWeight_one_axis`). -/
theorem planeWaveIntegral_zpow_neg_succ_sphereMulWeight_ne_printed (hn : 2 ≤ n) (he : Even n)
    (s : ℕ) {l : ℕ} (hl : l = n + 2 * s) :
    ¬EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n 1)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n 0 (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s 1 p) {p | p.1 < 0} := by
  intro h
  have h1 : (1 : CliffordPolynomial n) ∈ homogeneousMonogenicSubmodule n 0 :=
    mem_homogeneousMonogenicSubmodule_zero ⟨(1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ]
      ⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_one _ _)⟩, rfl⟩
  have hp : ((-1 : ℝ), (0 : EuclideanPoint n)) ∈ {p : ℝ × EuclideanPoint n | p.1 < 0} := by
    show (-1 : ℝ) < 0; norm_num
  have h2 := (planeWaveIntegral_zpow_neg_succ_sphereMulWeight_eq hn h1 s (l := l) (by omega)).2 hp
  have h3 := h hp
  dsimp only at h2 h3
  have h4 : (2 : ℝ) • planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
      (sphereMulWeight (sphereRestrictCoord n 1)) (-1, 0) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h2]; rw [h3, neg_smul, neg_add_cancel]
  obtain ⟨j, hj⟩ : ∃ j, l + 1 = 2 * j + 1 := by
    obtain ⟨m, hm⟩ := he; exact ⟨m + s, by omega⟩
  have hz := neg_I_zpow_neg_two_mul_add_one j
  rw [← hj] at hz
  rw [planeWaveIntegral_sphereMulWeight_one_axis
    (by rw [hz, Complex.mul_I_re, Complex.ofReal_im, neg_zero]), hz, Complex.mul_I_im,
    Complex.ofReal_re] at h4
  have h5 := congrArg (cliffordScalarCoord n) h4
  simp only [map_smul, cliffordScalarCoord_one, map_zero, smul_eq_mul, mul_one] at h5
  exact mul_ne_zero two_ne_zero (mul_ne_zero (sphereMeasure_real_univ_pos (by omega)).ne'
    (pow_ne_zero _ (by norm_num))) h5

end CliffordAnalysis
