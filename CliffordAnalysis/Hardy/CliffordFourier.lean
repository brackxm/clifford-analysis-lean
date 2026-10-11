/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.PlaneWaveGlobal
import CliffordAnalysis.CKSmooth.Exponential
import Mathlib.Analysis.Analytic.OfScalars

/-!
# The generalized Fourier transform

[BDS82, 30.8, p. 248]. For `φ` continuous with compact support on `ℝⁿ` the generalized Fourier
transform

`Fφ(x) = ∫_{ℝⁿ} E(t, x) φ(t) dt`   (`cliffordFourier`),

`E(t, x)` the exponential function of [BDS82, 15.4] (`CKSmooth/Exponential.lean`), is monogenic on
all of `ℝ^{n+1}` (`smoothCKMonogenicOnNhd_cliffordFourier`), the source's "left entire", and it is
the only monogenic function on `ℝ^{n+1}` with its values `∫ ∏ⱼ exp(tⱼ xⱼ eⱼ) φ(t) dt` on `x₀ = 0`
(`eq_cliffordFourier`). The source takes `φ` a test function; continuity suffices here. For `φ`
supported in `|t| ≤ R`, `‖Fφ(x)‖ ≤ C e^{R |x₀|}` (`exists_norm_cliffordFourier_le`), the estimate of
[BDS82, 30.9] without derivatives and polynomial weights, from `‖E(t, x)‖ ≤ C e^{|t| |x₀|}`
(`norm_cliffordExp_le`).

## The argument

`E(t, x) = cosh(|t| x₀) K(t, x) − sinh(|t| x₀)/|t| D K(t, x)` is written through the entire
functions `C(z) = ∑ zᵏ/(2k)!` and `S(z) = ∑ zᵏ/(2k+1)!` of `z = |t|² x₀²`
(`cliffordExp_eq_series`), which makes it smooth in `(x, t)` jointly, across `t = 0`
(`contDiff_cliffordExp`), and monogenic in `x` for every `t` (`smoothCKMonogenicAt_cliffordExp`);
the integral over the compact support is then monogenic by `smoothCKMonogenicOnNhd_integral_param`
(`Hardy/PlaneWaveGlobal.lean`).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff Nat

namespace CliffordAnalysis

/-- The entire function `C(z) = ∑ₖ zᵏ/(2k)!`, with `C(s y²) = cosh(√s y)` for `s ≥ 0`. -/
def coshSqrtSeries (z : ℝ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => (((2 * k).factorial : ℝ))⁻¹) z

/-- The entire function `S(z) = ∑ₖ zᵏ/(2k+1)!`, with `y S(s y²) = sinh(√s y)/√s` for `s > 0`. -/
def sinhSqrtSeries (z : ℝ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => (((2 * k + 1).factorial : ℝ))⁻¹) z

theorem radius_ofScalars_inv_factorial_comp {m : ℕ → ℕ} (hm : ∀ k, k ≤ m k) :
    (FormalMultilinearSeries.ofScalars ℝ (fun k => (((m k).factorial : ℝ))⁻¹)).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial (r : ℝ))
  calc ‖FormalMultilinearSeries.ofScalars ℝ (fun k => (((m k).factorial : ℝ))⁻¹) k‖ * (r : ℝ) ^ k
      ≤ ‖(((m k).factorial : ℝ))⁻¹‖ * (r : ℝ) ^ k := by
        rw [FormalMultilinearSeries.ofScalars_norm]
    _ ≤ (r : ℝ) ^ k / k.factorial := by
        rw [norm_inv, Real.norm_natCast, div_eq_mul_inv, mul_comm]
        gcongr
        exact hm k

theorem contDiff_coshSqrtSeries : ContDiff ℝ ∞ coshSqrtSeries := by
  have hr := radius_ofScalars_inv_factorial_comp (m := fun k => 2 * k) (fun k => by omega)
  have h := (FormalMultilinearSeries.ofScalars ℝ
    (fun k => (((2 * k).factorial : ℝ))⁻¹)).hasFPowerSeriesOnBall
      (by rw [hr]; exact ENNReal.zero_lt_top)
  rw [hr] at h
  exact (h.analyticOnNhd.mono (by simp)).contDiff

theorem contDiff_sinhSqrtSeries : ContDiff ℝ ∞ sinhSqrtSeries := by
  have hr := radius_ofScalars_inv_factorial_comp (m := fun k => 2 * k + 1) (fun k => by omega)
  have h := (FormalMultilinearSeries.ofScalars ℝ
    (fun k => (((2 * k + 1).factorial : ℝ))⁻¹)).hasFPowerSeriesOnBall
      (by rw [hr]; exact ENNReal.zero_lt_top)
  rw [hr] at h
  exact (h.analyticOnNhd.mono (by simp)).contDiff

/-- `C(s y²) = cosh(√s y)` for `s ≥ 0`. -/
theorem coshSqrtSeries_mul_sq {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    coshSqrtSeries (s * y ^ 2) = Real.cosh (√s * y) := by
  rw [Real.cosh_eq_tsum, coshSqrtSeries, FormalMultilinearSeries.ofScalars_sum_eq]
  congr 1
  funext k
  rw [smul_eq_mul, pow_mul (√s * y), mul_pow (√s) y 2, Real.sq_sqrt hs, div_eq_inv_mul]

/-- `y S(s y²) = sinh(√s y)/√s` for `s > 0`. -/
theorem mul_sinhSqrtSeries_mul_sq {s : ℝ} (hs : 0 < s) (y : ℝ) :
    y * sinhSqrtSeries (s * y ^ 2) = Real.sinh (√s * y) / √s := by
  have hr : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  rw [Real.sinh_eq_tsum, sinhSqrtSeries, FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left,
    ← tsum_div_const]
  congr 1
  funext k
  rw [smul_eq_mul, pow_succ (√s * y), pow_mul (√s * y), mul_pow (√s) y 2, Real.sq_sqrt hs.le]
  field_simp

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

theorem euclideanCliffordCoordinateEquiv_mul (a b : EuclideanCliffordAlgebra n) :
    𝔈 (a * b) = cliffordCoordMulCLM n (𝔈 a) (𝔈 b) := by
  rw [cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The ordered products `∏_{j ∈ L} exp(tⱼ xⱼ eⱼ)` are smooth in `(t, x)` jointly. -/
theorem contDiff_cliffordExpProduct (L : List (Fin n)) :
    ContDiff ℝ ∞ fun q : EuclideanPoint n × EuclideanPoint n =>
      𝔈 (cliffordExpProduct q.1 L q.2) := by
  induction L with
  | nil => simp only [cliffordExpProduct, List.map_nil, List.prod_nil]; exact contDiff_const
  | cons j L ih =>
    simp only [cliffordExpProduct_cons, euclideanCliffordCoordinateEquiv_mul]
    have hf : ContDiff ℝ ∞ fun q : EuclideanPoint n × EuclideanPoint n =>
        𝔈 (cliffordExpFactor q.1 j q.2) := by
      simp only [cliffordExpFactor, map_add, map_smul]
      exact ((Real.contDiff_cos.comp (by fun_prop)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (by fun_prop)).smul contDiff_const)
    exact ((cliffordCoordMulCLM n).contDiff.comp hf).clm_apply ih

theorem contDiff_cliffordExpBoundary :
    ContDiff ℝ ∞ fun q : EuclideanPoint n × EuclideanPoint n => 𝔈 (cliffordExpBoundary q.1 q.2) :=
  contDiff_cliffordExpProduct _

/-- `D K(t, x)` is smooth in `(t, x)` jointly. -/
theorem contDiff_smoothDirac_cliffordExpBoundary :
    ContDiff ℝ ∞ fun q : EuclideanPoint n × EuclideanPoint n =>
      𝔈 (smoothDirac (cliffordExpBoundary q.1) q.2) := by
  have hK : ContDiff ℝ ∞ (Function.uncurry fun (q : EuclideanPoint n × EuclideanPoint n)
      (y : EuclideanPoint n) => cliffordCoordinates (cliffordExpBoundary q.1) y) := by
    have he : (Function.uncurry fun (q : EuclideanPoint n × EuclideanPoint n)
        (y : EuclideanPoint n) => cliffordCoordinates (cliffordExpBoundary q.1) y) =
        (fun q : EuclideanPoint n × EuclideanPoint n => 𝔈 (cliffordExpBoundary q.1 q.2)) ∘
          fun r : (EuclideanPoint n × EuclideanPoint n) × EuclideanPoint n => (r.1.1, r.2) := by
      funext ⟨q, y⟩
      simp only [Function.uncurry_apply_pair, Function.comp_apply, cliffordCoordinates_apply]
    rw [he]
    exact (contDiff_cliffordExpBoundary (n := n)).comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hfun : (fun q : EuclideanPoint n × EuclideanPoint n =>
      𝔈 (smoothDirac (cliffordExpBoundary q.1) q.2)) = fun q =>
      ∑ i, cliffordCoordinateMulι i (fderiv ℝ (cliffordCoordinates (cliffordExpBoundary q.1)) q.2
        (standardBasisVector i)) := by
    funext q
    exact euclideanCliffordCoordinateEquiv_smoothDirac'
      ((cliffordSmooth_cliffordExpBoundary q.1).differentiable_cliffordCoordinates q.2)
  rw [hfun]
  exact ContDiff.sum fun i _ => (cliffordCoordinateMulι i).contDiff.comp
    (ContDiff.fderiv_apply (f := fun (q : EuclideanPoint n × EuclideanPoint n)
      (y : EuclideanPoint n) => cliffordCoordinates (cliffordExpBoundary q.1) y) (n := ∞) hK
      contDiff_snd contDiff_const (by simp))

/-- `K(0, x) = 1`. -/
theorem cliffordExpBoundary_zero : cliffordExpBoundary (0 : EuclideanPoint n) = fun _ => 1 := by
  funext x
  simp [cliffordExpBoundary, cliffordExpProduct, cliffordExpFactor]

/-- **`E(t, x)` through entire functions of `|t|² x₀²`**:
`E(t, x) = C(|t|² x₀²) K(t, x) − x₀ S(|t|² x₀²) D K(t, x)`, `t = 0` included. -/
theorem cliffordExp_eq_series (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExp t p = coshSqrtSeries ((∑ i, t i ^ 2) * p.1 ^ 2) • cliffordExpBoundary t p.2 -
      (p.1 * sinhSqrtSeries ((∑ i, t i ^ 2) * p.1 ^ 2)) •
        smoothDirac (cliffordExpBoundary t) p.2 := by
  have hs : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [cliffordExp, coshSqrtSeries_mul_sq hs]
  rcases hs.lt_or_eq with hpos | hzero
  · rw [mul_sinhSqrtSeries_mul_sq hpos]
  · have ht : t = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (t i)).1 hzero.symm i
        (Finset.mem_univ _)
      simpa using this
    subst ht
    rw [cliffordExpBoundary_zero]
    have hD : smoothDirac (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) p.2 =
        0 := by
      simp [smoothDirac, smoothPartial_const]
    rw [hD]
    simp

/-- **`E(t, x)` is smooth in `(x, t)` jointly.** -/
theorem contDiff_cliffordExp :
    ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (cliffordExp q.2 q.1) := by
  have hs : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      (∑ i, q.2 i ^ 2) * q.1.1 ^ 2 :=
    (ContDiff.sum fun i _ => by fun_prop).mul (by fun_prop)
  have hsw : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => (q.2, q.1.2) :=
    contDiff_snd.prodMk contDiff_fst.snd
  have hfun : (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (cliffordExp q.2 q.1)) =
      fun q => coshSqrtSeries ((∑ i, q.2 i ^ 2) * q.1.1 ^ 2) • 𝔈 (cliffordExpBoundary q.2 q.1.2) -
        (q.1.1 * sinhSqrtSeries ((∑ i, q.2 i ^ 2) * q.1.1 ^ 2)) •
          𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2) := by
    funext q
    rw [cliffordExp_eq_series, map_sub, map_smul, map_smul]
  have hK : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      𝔈 (cliffordExpBoundary q.2 q.1.2) := by
    have h1 := (contDiff_cliffordExpBoundary (n := n)).comp hsw
    exact h1
  have hDK : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2) := by
    have h1 := (contDiff_smoothDirac_cliffordExpBoundary (n := n)).comp hsw
    exact h1
  have hC : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      coshSqrtSeries ((∑ i, q.2 i ^ 2) * q.1.1 ^ 2) := contDiff_coshSqrtSeries.comp hs
  have hS : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      q.1.1 * sinhSqrtSeries ((∑ i, q.2 i ^ 2) * q.1.1 ^ 2) :=
    contDiff_fst.fst.mul (contDiff_sinhSqrtSeries.comp hs)
  rw [hfun]
  exact (hC.smul hK).sub (hS.smul hDK)

/-- `E(0, x) = 1`. -/
theorem cliffordExp_zero_left : cliffordExp (0 : EuclideanPoint n) = fun _ => 1 := by
  funext p
  rw [cliffordExp_eq_series, cliffordExpBoundary_zero]
  have hD : smoothDirac (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) p.2 = 0 := by
    simp [smoothDirac, smoothPartial_const]
  rw [hD]
  simp [coshSqrtSeries, FormalMultilinearSeries.ofScalarsSum_zero]

/-- **`E(t, ·)` is monogenic on `ℝ^{n+1}` for every `t`**, `t = 0` included. -/
theorem smoothCKMonogenicAt_cliffordExp (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    SmoothCKMonogenicAt (cliffordExp t) p := by
  refine ⟨?_, ?_⟩
  · have h := (contDiff_cliffordExp (n := n)).comp (contDiff_id.prodMk (contDiff_const (c := t)))
    exact h.contDiffAt
  · rcases eq_or_ne t 0 with rfl | ht
    · rw [cliffordExp_zero_left]
      simp [smoothCKDirac, smoothCKTimeDerivative, smoothCKSpatialDirac, smoothDirac,
        smoothPartial_const]
      rfl
    · exact smoothCKDirac_cliffordExp ht p

/-- **The generalized Fourier transform** `Fφ(x) = ∫_{ℝⁿ} E(t, x) φ(t) dt` [BDS82, 30.8, p. 248],
`φ` in coordinates. -/
def cliffordFourier (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ t, cliffordCoordMulCLM n (𝔈 (cliffordExp t p)) (u t))

/-- **The generalized Fourier transform of a test function is left entire** [BDS82, 30.8, p. 248]:
for `φ` continuous with compact support, `Fφ` is monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_cliffordFourier
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) : SmoothCKMonogenicOnNhd (cliffordFourier u) univ := by
  obtain ⟨R, hR⟩ := huc.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
  set s : Set (EuclideanPoint n) := Metric.closedBall 0 R
  have hs : MeasurableSet s := measurableSet_closedBall
  have : CompactSpace s := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  set μ : Measure s := Measure.comap ((↑) : s → EuclideanPoint n) volume
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_univ, Subtype.range_coe]
    exact measure_closedBall_lt_top
  have h0 : ∀ t ∉ s, u t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hR h)
  set K : (ℝ × EuclideanPoint n) × (EuclideanPoint n × EuclideanCliffordCoordinates n) →
      EuclideanCliffordCoordinates n :=
    fun q => cliffordCoordMulCLM n (𝔈 (cliffordExp q.2.1 q.1)) q.2.2
    with hKdef
  have hK : ContDiffOn ℝ ∞ K univ := by
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) ×
        (EuclideanPoint n × EuclideanCliffordCoordinates n) => 𝔈 (cliffordExp q.2.1 q.1) := by
      have hp : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) ×
          (EuclideanPoint n × EuclideanCliffordCoordinates n) => (q.1, q.2.1) := by fun_prop
      have h := (contDiff_cliffordExp (n := n)).comp hp
      exact h
    exact (((cliffordCoordMulCLM n).contDiff.comp h1).clm_apply contDiff_snd.snd).contDiffOn
  have hj : Continuous fun a : s => ((a : EuclideanPoint n), u a) :=
    continuous_subtype_val.prodMk (hu.comp continuous_subtype_val)
  have hmain := smoothCKMonogenicOnNhd_integral_param (μ := μ) isOpen_univ hK hj
    (c := fun _ => (1 : ℝ)) continuous_const isOpen_univ (fun _ _ _ => trivial)
    (fun a p _ => by
      have hm := (smoothCKMonogenicAt_cliffordExp (a : EuclideanPoint n) p).mul_const
        ((𝔈).symm (u a))
      have hfun : (fun q => (𝔈).symm (K (q, (a : EuclideanPoint n), u a))) =
          fun q => cliffordExp (a : EuclideanPoint n) q * (𝔈).symm (u a) := by
        funext q
        rw [hKdef]
        simp only [cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply]
      rw [hfun]
      exact hm.2)
  have hfeq : cliffordFourier u = fun p => (𝔈).symm
      (∫ a : s, (1 : ℝ) • K (p, (a : EuclideanPoint n), u a) ∂μ) := by
    funext p
    simp only [cliffordFourier, one_smul, hKdef]
    congr 1
    rw [integral_subtype_comap hs (f := fun t => cliffordCoordMulCLM n (𝔈 (cliffordExp t p)) (u t)),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [h0 t ht, map_zero]]
  rw [hfeq]
  exact hmain

/-- On `x₀ = 0`, `Fφ(x) = ∫ ∏ⱼ exp(tⱼ xⱼ eⱼ) φ(t) dt`. -/
theorem cliffordFourier_zero_fst (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x : EuclideanPoint n) :
    cliffordFourier u (0, x) =
      (𝔈).symm (∫ t, cliffordCoordMulCLM n (𝔈 (cliffordExpBoundary t x)) (u t)) := by
  simp only [cliffordFourier, cliffordExp_zero_fst]

/-- **`Fφ` is the only monogenic extension of its restriction** [BDS82, 30.8, p. 248], `n ≥ 1`:
a function monogenic on `ℝ^{n+1}` with the values `∫ ∏ⱼ exp(tⱼ xⱼ eⱼ) φ(t) dt` on `x₀ = 0` is
`Fφ`. -/
theorem eq_cliffordFourier (hn : 1 ≤ n) {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hG : SmoothCKMonogenicOnNhd G univ)
    (h0 : ∀ x, G (0, x) =
      (𝔈).symm (∫ t, cliffordCoordMulCLM n (𝔈 (cliffordExpBoundary t x)) (u t))) :
    G = cliffordFourier u := by
  funext p
  exact eqOn_of_smoothCKMonogenicOnNhd hn isOpen_univ isPreconnected_univ hG
    (smoothCKMonogenicOnNhd_cliffordFourier hu huc) isOpen_univ subset_rfl
    (p₀ := (0, 0)) (mem_univ _) rfl
    (fun q _ hq => by
      obtain ⟨t, x⟩ := q
      simp only at hq
      subst hq
      rw [h0, cliffordFourier_zero_fst]) (mem_univ p)

/-! ## The growth of `Fφ` -/

/-- The norm of the product in coordinates. -/
theorem norm_euclideanCliffordCoordinateEquiv_mul_le (a b : EuclideanCliffordAlgebra n) :
    ‖𝔈 (a * b)‖ ≤ ‖cliffordCoordMulCLM n‖ * ‖𝔈 a‖ * ‖𝔈 b‖ := by
  rw [euclideanCliffordCoordinateEquiv_mul]
  exact ((cliffordCoordMulCLM n) (𝔈 a)).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_right ((cliffordCoordMulCLM n).le_opNorm _) (norm_nonneg _))

/-- A bound for the coordinates of `1` and of all `eⱼ`. -/
def cliffordExpFactorBound (n : ℕ) : ℝ :=
  ‖euclideanCliffordCoordinateEquiv n 1‖ + ∑ j : Fin n,
    ‖euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))‖

theorem norm_ι_standardBasisVector_le (j : Fin n) :
    ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))‖ ≤
      cliffordExpFactorBound n := by
  unfold cliffordExpFactorBound
  have := Finset.single_le_sum (f := fun j : Fin n => ‖𝔈 (CliffordAlgebra.ι
    (euclideanQuadraticForm n) (standardBasisVector j))‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)
  linarith [norm_nonneg (𝔈 1)]

theorem norm_cliffordExpFactor_le (t : EuclideanPoint n) (j : Fin n) (x : EuclideanPoint n) :
    ‖𝔈 (cliffordExpFactor t j x)‖ ≤ cliffordExpFactorBound n := by
  unfold cliffordExpFactor
  rw [map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 := Real.abs_cos_le_one (t j * x j)
  have h2 := Real.abs_sin_le_one (t j * x j)
  have h3 := norm_ι_standardBasisVector_le (n := n) j
  unfold cliffordExpFactorBound at h3 ⊢
  have h4 : ∑ k : Fin n, ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k))‖
      ≥ ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))‖ :=
    Finset.single_le_sum (f := fun j : Fin n => ‖𝔈 (CliffordAlgebra.ι
      (euclideanQuadraticForm n) (standardBasisVector j))‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
  simp only [Real.norm_eq_abs]
  nlinarith [norm_nonneg (𝔈 1), norm_nonneg (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
    (standardBasisVector j))), abs_nonneg (Real.cos (t j * x j)), abs_nonneg (Real.sin (t j * x j))]

theorem norm_cliffordExpFactorDeriv_le (t : EuclideanPoint n) (j : Fin n) (x : EuclideanPoint n) :
    ‖𝔈 (cliffordExpFactorDeriv t j x)‖ ≤ |t j| * cliffordExpFactorBound n := by
  have he : cliffordExpFactorDeriv t j x = t j • (Real.cos (t j * x j + Real.pi / 2) •
      (1 : EuclideanCliffordAlgebra n) + Real.sin (t j * x j + Real.pi / 2) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, cliffordExpFactorDeriv, smul_add,
      smul_smul, smul_smul]
    congr 2; ring
  rw [he, map_smul, norm_smul, Real.norm_eq_abs]
  gcongr
  have h := norm_cliffordExpFactor_le (n := n) (fun _ => 1) j (fun _ => t j * x j + Real.pi / 2)
  simpa [cliffordExpFactor] using h

theorem cliffordExpFactorBound_nonneg : 0 ≤ cliffordExpFactorBound n :=
  add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- `‖K_L(t, x)‖ ≤ ‖1‖ (M c)^{|L|}`, uniformly in `t` and `x`. -/
theorem norm_cliffordExpProduct_le (t : EuclideanPoint n) (L : List (Fin n))
    (x : EuclideanPoint n) :
    ‖𝔈 (cliffordExpProduct t L x)‖ ≤
      ‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ L.length := by
  induction L with
  | nil => simp [cliffordExpProduct]
  | cons j L ih =>
    rw [cliffordExpProduct_cons]
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    have h1 := norm_cliffordExpFactor_le t j x
    have hM := norm_nonneg (cliffordCoordMulCLM n)
    have hc := cliffordExpFactorBound_nonneg (n := n)
    calc ‖cliffordCoordMulCLM n‖ * ‖𝔈 (cliffordExpFactor t j x)‖ * ‖𝔈 (cliffordExpProduct t L x)‖
        ≤ ‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n *
            (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ L.length) := by
          have : 0 ≤ ‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n := mul_nonneg hM hc
          gcongr
      _ = _ := by rw [List.length_cons, pow_succ]; ring

/-- `‖∂ᵢ K_L(t, x)‖ ≤ |tᵢ| |L| ‖1‖ (M c)^{|L|}`, uniformly in `x`. -/
theorem norm_smoothPartial_cliffordExpProduct_le (t : EuclideanPoint n) (i : Fin n)
    (L : List (Fin n)) (x : EuclideanPoint n) :
    ‖𝔈 (smoothPartial i (cliffordExpProduct t L) x)‖ ≤
      |t i| * L.length *
        (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ L.length) := by
  induction L generalizing x with
  | nil =>
    have h : cliffordExpProduct t [] = fun _ => 1 := by funext x; simp [cliffordExpProduct]
    rw [h, smoothPartial_const]
    simp
  | cons j L ih =>
    have hM := norm_nonneg (cliffordCoordMulCLM n)
    have hc := cliffordExpFactorBound_nonneg (n := n)
    have h1 : cliffordExpProduct t (j :: L) =
        fun y => cliffordExpFactor t j y * cliffordExpProduct t L y := cliffordExpProduct_cons t j L
    rw [h1, smoothPartial_mul_apply i
      ((cliffordSmooth_cliffordExpFactor t j).differentiable_cliffordCoordinates x)
      ((cliffordSmooth_cliffordExpProduct t L).differentiable_cliffordCoordinates x), map_add]
    refine (norm_add_le _ _).trans ?_
    have hP := norm_cliffordExpProduct_le t L x
    have hf := norm_cliffordExpFactor_le t j x
    have hd : ‖𝔈 (smoothPartial i (cliffordExpFactor t j) x)‖ ≤
        |t i| * cliffordExpFactorBound n := by
      rw [smoothPartial_cliffordExpFactor]
      split_ifs with hij
      · subst hij; exact norm_cliffordExpFactorDeriv_le t i x
      · simp only [map_zero, norm_zero]; positivity
    set B := ‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ L.length
    have hB : 0 ≤ B := by positivity
    have e1 := (norm_euclideanCliffordCoordinateEquiv_mul_le
      (smoothPartial i (cliffordExpFactor t j) x) (cliffordExpProduct t L x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hd hM) hP (norm_nonneg _) (by positivity))
    have e2 := (norm_euclideanCliffordCoordinateEquiv_mul_le
      (cliffordExpFactor t j x) (smoothPartial i (cliffordExpProduct t L) x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hf hM) (ih x) (norm_nonneg _) (by positivity))
    rw [List.length_cons, pow_succ]
    have : ‖𝔈 1‖ * ((‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ L.length *
        (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n)) =
        B * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) := by ring
    rw [this]
    push_cast
    nlinarith [abs_nonneg (t i), mul_nonneg hM hc]

theorem cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.2 (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.2 (neg_le_abs y)
  linarith

theorem abs_sinh_le_exp_abs (y : ℝ) : |Real.sinh y| ≤ Real.exp |y| := by
  rw [Real.abs_sinh, Real.sinh_eq]
  have := Real.exp_pos (-|y|)
  have := Real.exp_pos |y|
  linarith

/-- `‖D K(t, x)‖ ≤ |t| n² M c ‖1‖ (M c)ⁿ`, uniformly in `x`. -/
theorem norm_smoothDirac_cliffordExpBoundary_le (t x : EuclideanPoint n) :
    ‖𝔈 (smoothDirac (cliffordExpBoundary t) x)‖ ≤ √(∑ i, t i ^ 2) *
      (n * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) * (n *
        (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n))) := by
  have hM := norm_nonneg (cliffordCoordMulCLM n)
  have hc := cliffordExpFactorBound_nonneg (n := n)
  set B := (n : ℝ) * (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n)
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ i : Fin n,
      ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        smoothPartial i (cliffordExpBoundary t) x)‖ ≤
      √(∑ i, t i ^ 2) * ((‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) * B) := fun i => by
    rw [smul_eq_mul]
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    have h1 := norm_ι_standardBasisVector_le (n := n) i
    have h2 := norm_smoothPartial_cliffordExpProduct_le t i (List.finRange n) x
    rw [List.length_finRange] at h2
    have ht : |t i| ≤ √(∑ i, t i ^ 2) := Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2' : ‖𝔈 (smoothPartial i (cliffordExpBoundary t) x)‖ ≤ √(∑ i, t i ^ 2) * B := by
      refine h2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ht hB
    calc ‖cliffordCoordMulCLM n‖ * ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
          (standardBasisVector i))‖ * ‖𝔈 (smoothPartial i (cliffordExpBoundary t) x)‖
        ≤ ‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n * (√(∑ i, t i ^ 2) * B) := by
          gcongr
      _ = _ := by ring
  unfold smoothDirac
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  ring

/-- **`‖E(t, x)‖ ≤ C e^{|t| |x₀|}`**, `C` independent of `t` and `x`. -/
theorem norm_cliffordExp_le (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (cliffordExp t p)‖ ≤ (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n +
      n * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) * (n *
        (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n))) *
      Real.exp (√(∑ i, t i ^ 2) * |p.1|) := by
  have hM := norm_nonneg (cliffordCoordMulCLM n)
  have hc := cliffordExpFactorBound_nonneg (n := n)
  set a := √(∑ i, t i ^ 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  set BK := ‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n
  set BD := (n : ℝ) * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) *
    (n * (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n))
  have hK : ‖𝔈 (cliffordExpBoundary t p.2)‖ ≤ BK := by
    have := norm_cliffordExpProduct_le t (List.finRange n) p.2
    rwa [List.length_finRange] at this
  have hD := norm_smoothDirac_cliffordExpBoundary_le t p.2
  have hE : Real.exp |a * p.1| = Real.exp (a * |p.1|) := by rw [abs_mul, abs_of_nonneg ha]
  have hcosh := cosh_le_exp_abs (a * p.1)
  have hsinh := abs_sinh_le_exp_abs (a * p.1)
  rw [hE] at hcosh hsinh
  have hcosh0 : 0 ≤ Real.cosh (a * p.1) := (Real.cosh_pos _).le
  unfold cliffordExp
  rw [map_sub, map_smul, map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcosh0]
  have h2 : |Real.sinh (a * p.1) / a| * ‖𝔈 (smoothDirac (cliffordExpBoundary t) p.2)‖ ≤
      Real.exp (a * |p.1|) * BD := by
    rcases ha.lt_or_eq with hpos | hzero
    · rw [abs_div, abs_of_pos hpos]
      calc |Real.sinh (a * p.1)| / a * ‖𝔈 (smoothDirac (cliffordExpBoundary t) p.2)‖
          ≤ |Real.sinh (a * p.1)| / a * (a * BD) := by gcongr
        _ = |Real.sinh (a * p.1)| * BD := by field_simp
        _ ≤ Real.exp (a * |p.1|) * BD := by gcongr
    · rw [← hzero]
      simp only [div_zero, abs_zero, zero_mul]
      positivity
  have h1 : Real.cosh (a * p.1) * ‖𝔈 (cliffordExpBoundary t p.2)‖ ≤ Real.exp (a * |p.1|) * BK :=
    mul_le_mul hcosh hK (norm_nonneg _) (Real.exp_pos _).le
  nlinarith

/-- **The growth of `Fφ`** [BDS82, 30.9, pp. 248–249, the case `α = β = 0`]: for `φ` continuous with
support in `|t| ≤ R`, `‖Fφ(x)‖ ≤ C e^{R |x₀|}` on `ℝ^{n+1}`. -/
theorem exists_norm_cliffordFourier_le {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) {R : ℝ}
    (hR : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n, ‖𝔈 (cliffordFourier u p)‖ ≤ C * Real.exp (R * |p.1|) := by
  set BE := ‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n +
    n * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) * (n *
      (‖𝔈 1‖ * (‖cliffordCoordMulCLM n‖ * cliffordExpFactorBound n) ^ n))
  have hM := norm_nonneg (cliffordCoordMulCLM n)
  have hc := cliffordExpFactorBound_nonneg (n := n)
  have hBE : 0 ≤ BE := by positivity
  have hint : Integrable (fun t => ‖u t‖) := hu.norm.integrable_of_hasCompactSupport huc.norm
  refine ⟨‖cliffordCoordMulCLM n‖ * BE * ∫ t, ‖u t‖, fun p => ?_⟩
  rw [cliffordFourier, LinearEquiv.apply_symm_apply]
  have hpt : ∀ t, ‖cliffordCoordMulCLM n (𝔈 (cliffordExp t p)) (u t)‖ ≤
      ‖cliffordCoordMulCLM n‖ * BE * Real.exp (R * |p.1|) * ‖u t‖ := fun t => by
    by_cases h0 : u t = 0
    · rw [h0, map_zero, norm_zero, mul_zero]
    · have hE := norm_cliffordExp_le t p
      have hexp : Real.exp (√(∑ i, t i ^ 2) * |p.1|) ≤ Real.exp (R * |p.1|) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hR t h0) (abs_nonneg _))
      calc ‖cliffordCoordMulCLM n (𝔈 (cliffordExp t p)) (u t)‖
          ≤ ‖cliffordCoordMulCLM n‖ * ‖𝔈 (cliffordExp t p)‖ * ‖u t‖ :=
            ((cliffordCoordMulCLM n) (𝔈 (cliffordExp t p))).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right ((cliffordCoordMulCLM n).le_opNorm _) (norm_nonneg _))
        _ ≤ ‖cliffordCoordMulCLM n‖ * (BE * Real.exp (R * |p.1|)) * ‖u t‖ := by
            gcongr
            exact hE.trans (mul_le_mul_of_nonneg_left hexp hBE)
        _ = _ := by ring
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  apply le_of_eq
  ring
