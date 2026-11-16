/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.CauchyTransformBoundaryValues
public import CliffordAnalysis.Spherical.NormalizedRadialDistributions
public import CliffordAnalysis.Harmonic.Riesz.RieszKernelComplex
public import CliffordAnalysis.FunctionTheory.CliffordHeaviside
public import ClassicalAnalysis.HilbertDiracPowerFourier
public import CliffordAnalysis.FunctionTheory.PolymonogenicFundamentalSolution
public import CliffordAnalysis.Transform.TemperedDiracSolvability

/-!
# The boundary values of the Cauchy kernel and the Hilbert kernel

[BDeS05, §§4.1–4.2, pp. 4–9]. The Cauchy kernel of `∂_{x₀} + ∂`,
`E(x₀, x) = (1/a_{m+1}) (x₀ − x)/|x₀ + x|^{m+1}` (`ckCauchyKernel` divided by `a_{m+1}`), tends as
`x₀ → 0±` to `±½δ + ½𝓗` in `ℝ^m`, `𝓗 = (2/a_{m+1}) Pv ω̄/r^m` the Hilbert kernel, and the Cauchy
transform `C[f](x₀, x) = ∫ E(x₀, x − y) f(y) dy` of a test function to `±½f + ½H[f]` (the
Plemelj–Sokhotski formula), `H[f](x) = (2/a_{m+1}) Pv ∫ ū/|u|^{m+1} f(x − u) dV(u)`. Here, from the
one-sided limits of `Hardy/CauchyTransformBoundaryValues.lean`:

* `tendsto_setIntegral_cliffordCauchySingular` — the singular part `S(0, t)` of the Cauchy
  transform is the principal value `lim_{ε→0+} ∫_{|y|>ε} y/|y|^{m+1} φ(t − y) dy`, the integral
  of `y/|y|^{m+1}` over the annuli `ε < |y| < 1` vanishing by oddness;
* `tendsto_cauchyTransform_plemelj` — **the Plemelj–Sokhotski formula** for Clifford-valued test
  functions `f`, `C[f](x₀, x) → ±½f(x) + ½H[f](x)` as `x₀ → 0±`, the principal value existing;
* `tendsto_cauchyKernel_pairing` — **`E(0±, ·) = ±½δ + ½𝓗`** as distributions on
  Clifford-valued test functions `Ψ`: `∫ E(x₀, x)Ψ(x) dx → ±½Ψ(0) + ½⟨𝓗, Ψ⟩`;
* `tendsto_poisson_pairing` — the Poisson kernel and its conjugate,
  `P_{x₀} = E(x₀, ·) − E(−x₀, ·) → ±δ` and `Q_{x₀} = E(x₀, ·) + E(−x₀, ·) → 𝓗`;
* `tendsto_cauchyKernel_diracPow` — **[BDeS05, Proposition 4.1]**,
  `E^{(p)}(0±) = ±½∂ᵖδ + ½𝓗∂ᵖ` on real test functions;
* `tendsto_poisson_scalar`, `tendsto_hilbertKernel_pairing_scalar`, `tendsto_conjPoisson_scalar` —
  the same in coordinates, `⟨𝓗, ψ⟩ = −(2/a_{m+1})∑ⱼ⟨U_{−m}, ψ⟩ⱼeⱼ`;
* `tendsto_poisson_dirac`, `tendsto_poisson_hilbertDirac` — [BDeS05, Corollaries 4.1–4.2] at
  `p = 1`, the first with the sign corrected (`exists_not_tendsto_poisson_dirac_printed`), through
  integration by parts (`integral_coordDeriv_mul`);
* `cauchyKernelDiracPow`, `smoothCKMonogenicOnNhd_cauchyKernelDiracPow` — `E^{(p)} = E∂ᵖ` is left
  monogenic off the origin;
* `ckDistributionalSpatialRightDirac`, `ckDistributionalDirac_cauchyKernelDiracPow` —
  `(∂_{x₀} + ∂)E^{(p)} = ∂ᵖδ` as distributions on `ℝ^{m+1}`, `∂` from the right commuting with
  `∂_{x₀} + ∂` (`ckDistributionalDirac_spatialRightDirac`);
* `hilbertTransform`, `tendsto_hilbertTransform`, `smoothDirac_hilbertTransform` — the Hilbert
  transform `H[f]` as the principal value, and **`H[∂f] = ∂H[f]`** [BDeS05, p. 7], through
  `S[u](0, x) = ∑ⱼ eⱼ⟨U_{−m}, u(x − ·)⟩ⱼ` (`cliffordCauchySingular_eq_sum`), differentiation under
  `U_{−m}` (`hasDerivAt_cliffordCauchySingular`) and the symmetry `⟨U_{−m}, ∂ⱼψ⟩ₖ = ⟨U_{−m}, ∂ₖψ⟩ⱼ`;
* `iVec_unitDirection_mul_self` — `(iω)² = 1`, the symbol of `H² = 1` [BDeS05, p. 10].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal Distributions

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

theorem ckSqNorm_zero_neg (y : EuclideanPoint n) :
    ckSqNorm (((0 : ℝ), -y) : ℝ × EuclideanPoint n) = ckSqNorm (((0 : ℝ), y) : ℝ × EuclideanPoint n) := by
  simp [ckSqNorm, euclideanNormSq]

/-- **The principal value is the singular part**, `n ≥ 1`: for `φ` Hölder with compact support,
`∫_{|y|>ε} (|y|²)^{−(n+1)/2} y φ(t − y) dy → S(0, t)` as `ε → 0+`. -/
theorem tendsto_setIntegral_cliffordCauchySingular (hn : 1 ≤ n) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) (t : EuclideanPoint n) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint n | ε < euclideanNorm y},
        ckSqNorm (((0 : ℝ), y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) •
          cliffordMulCoord n (ckVectorCoordCLM n y) (u (t - y)))
      (𝓝[>] 0) (𝓝 (cliffordCauchySingular u ((0 : ℝ), t))) := by
  set g := cauchySingularIntegrand u (((0 : ℝ), t) : ℝ × EuclideanPoint n)
  have hg : Integrable g := integrable_cauchySingularIntegrand hn hu hr huc _
  have hmeasA : ∀ ε : ℝ, MeasurableSet {y : EuclideanPoint n | ε < euclideanNorm y} := fun ε =>
    measurableSet_lt measurable_const measurable_euclideanNorm
  set K : EuclideanPoint n → ℝ := fun y =>
    ckSqNorm (((0 : ℝ), y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2)
  -- the subtracted term integrates to zero on each `{ε < |y|}`
  set w : EuclideanPoint n → EuclideanCliffordCoordinates n := fun y =>
    K y • cliffordMulCoord n (ckVectorCoordCLM n y)
      ((ball (0 : EuclideanPoint n) 1).indicator (fun _ => u t) y)
  have hw0 : ∀ ε : ℝ, ∫ y in {y : EuclideanPoint n | ε < euclideanNorm y}, w y = 0 := fun ε => by
    rw [← integral_indicator (hmeasA ε)]
    refine ClassicalAnalysis.integral_eq_zero_of_odd volume _ fun y => ?_
    have hK : K (-y) = K y := by simp only [K, ckSqNorm_zero_neg]
    simp only [indicator, mem_ofPred_eq, euclideanNorm_neg_eq, w, hK, mem_ball_zero_iff, norm_neg,
      map_neg, neg_apply, smul_neg]
    split_ifs <;> simp
  -- `w` is integrable on `{ε < |y|}` for `ε > 0`
  have hwi : ∀ ε : ℝ, 0 < ε → IntegrableOn w {y : EuclideanPoint n | ε < euclideanNorm y} := by
    intro ε hε
    have hwm : AEStronglyMeasurable w (volume.restrict {y | ε < euclideanNorm y}) := by
      have h1 : Measurable K := (continuous_ckSqNorm.comp (by fun_prop : Continuous fun y :
        EuclideanPoint n => (((0 : ℝ), y) : ℝ × EuclideanPoint n))).measurable.pow_const _
      have h2 : Measurable fun y : EuclideanPoint n =>
          (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u t) y :=
        measurable_const.indicator measurableSet_ball
      have h3 : Continuous fun q : EuclideanPoint n × EuclideanCliffordCoordinates n =>
          cliffordMulCoord n (ckVectorCoordCLM n q.1) q.2 :=
        ((cliffordMulCoord n).continuous.comp
          ((ckVectorCoordCLM n).continuous.comp continuous_fst)).clm_apply continuous_snd
      exact (h1.smul (h3.measurable.comp (measurable_id.prodMk h2))).aestronglyMeasurable
    refine Integrable.mono' (g := (ball (0 : EuclideanPoint n) 1).indicator
      (fun _ => ε ^ (-((n : ℝ) + 1)) * (‖cliffordMulCoord n‖ * ‖ckVectorCoordCLM n‖ * ‖u t‖))) ?_
      hwm ?_
    · exact (integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne enorm_ne_top) |>.integrableOn
    · refine (ae_restrict_iff' (hmeasA ε)).2 (Eventually.of_forall fun y hy => ?_)
      have hy' : ε < euclideanNorm y := hy
      by_cases hb : y ∈ ball (0 : EuclideanPoint n) 1
      · have hyn : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hb).le
        rw [indicator_of_mem hb]
        simp only [w]
        rw [indicator_of_mem hb]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ckSqNorm_nonneg _) _)]
        have hK : K y ≤ ε ^ (-((n : ℝ) + 1)) := by
          simp only [K, ckSqNorm, ← sq_euclideanNorm]
          rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast, ← Real.rpow_mul
            (euclideanNorm_nonneg y)]
          rw [show ((2 : ℕ) : ℝ) * (-((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) by push_cast; ring]
          exact Real.rpow_le_rpow_of_nonpos hε hy'.le (by linarith)
        have hM : ‖cliffordMulCoord n (ckVectorCoordCLM n y) (u t)‖ ≤
            ‖cliffordMulCoord n‖ * ‖ckVectorCoordCLM n‖ * ‖u t‖ := by
          refine ((cliffordMulCoord n (ckVectorCoordCLM n y)).le_opNorm _).trans ?_
          refine mul_le_mul_of_nonneg_right (((cliffordMulCoord n).le_opNorm _).trans ?_)
            (norm_nonneg _)
          calc ‖cliffordMulCoord n‖ * ‖ckVectorCoordCLM n y‖
              ≤ ‖cliffordMulCoord n‖ * (‖ckVectorCoordCLM n‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left ((ckVectorCoordCLM n).le_opNorm _)
                  (norm_nonneg (cliffordMulCoord n))
            _ ≤ ‖cliffordMulCoord n‖ * ‖ckVectorCoordCLM n‖ := by
                rw [← mul_assoc]
                exact mul_le_of_le_one_right (by positivity) hyn
        exact mul_le_mul hK hM (norm_nonneg _) (Real.rpow_nonneg hε.le _)
      · rw [indicator_of_notMem hb]
        simp [w, indicator_of_notMem hb]
  -- the truncated integrals are those of `g`
  have heq : ∀ ε : ℝ, 0 < ε → (∫ y in {y : EuclideanPoint n | ε < euclideanNorm y},
      K y • cliffordMulCoord n (ckVectorCoordCLM n y) (u (t - y))) =
        ∫ y in {y : EuclideanPoint n | ε < euclideanNorm y}, g y := by
    intro ε hε
    have hsplit : ∀ y, K y • cliffordMulCoord n (ckVectorCoordCLM n y) (u (t - y)) = g y + w y :=
      fun y => by
        simp only [g, cauchySingularIntegrand, w, K, map_sub, smul_sub]
        abel
    simp only [hsplit]
    rw [integral_add hg.integrableOn (hwi ε hε), hw0, add_zero]
  -- dominated convergence
  have hlim : Tendsto (fun ε : ℝ => ∫ y, {y : EuclideanPoint n | ε < euclideanNorm y}.indicator g y)
      (𝓝[>] 0) (𝓝 (∫ y, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖) ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun ε => (hg.aestronglyMeasurable.indicator (hmeasA ε))
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun y => by
        rw [norm_indicator_eq_indicator_norm]
        exact indicator_le_self' (fun _ _ => norm_nonneg _) y
    · have hne : ∀ᵐ y : EuclideanPoint n, y ≠ 0 := by
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        rw [ae_iff]; simp
      filter_upwards [hne] with y hy
      have hpos : 0 < euclideanNorm y := lt_of_le_of_ne (euclideanNorm_nonneg y) fun h => hy (by
        funext i
        have := abs_apply_le_euclideanNorm y i
        rw [← h] at this
        simpa using abs_nonpos_iff.1 this)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
      rw [indicator_of_mem (show y ∈ {y : EuclideanPoint n | ε < euclideanNorm y} from hε.2)]
  rw [cliffordCauchySingular]
  refine (hlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_indicator (hmeasA ε), heq ε hε]


/-! ## The Cauchy kernel, the Hilbert kernel and the Plemelj–Sokhotski formula -/

variable (n) in
/-- **The Cauchy kernel** `E(x₀, x) = (1/a_{m+1}) (x₀ − x)/|x₀ + x|^{m+1}` [BDeS05, p. 5],
`a_{m+1}` the area of `S^m`. -/
def cauchyKernelE (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ((sphereMeasure (n + 1)).real univ)⁻¹ • ckCauchyKernel n p

variable (n) in
/-- **The Hilbert kernel** `𝓗(x) = (2/a_{m+1}) x̄/|x|^{m+1}` [BDeS05, p. 5], `= 2E(0, x)` off `0`. -/
def hilbertKernel (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (2 / (sphereMeasure (n + 1)).real univ) • ckCauchyKernel n ((0 : ℝ), x)

theorem coords_ckCauchyKernel_zero (x : EuclideanPoint n) :
    𝔈 (ckCauchyKernel n ((0 : ℝ), x)) =
      -(ckSqNorm (((0 : ℝ), x) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) •
        ckVectorCoordCLM n x) := by
  rw [ckCauchyKernel_eq_smul_conj, ckParavectorConj, map_zero, zero_sub, smul_neg, map_neg,
    map_smul, ckVectorCoordCLM_apply]

/-- Smooth compactly supported functions are Hölder of exponent `1`. -/
theorem exists_holderWith_one_of_contDiff {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) : ∃ C : ℝ≥0, HolderWith C 1 u := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport huc hu (by simp)
  exact ⟨C, holderWith_one.2 hC⟩

theorem cauchyTransform_eq_ckCoordinates {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (x₀ : ℝ) (x : EuclideanPoint n) :
    ∫ y, 𝔈 (cauchyKernelE n (x₀, x - y) * f y) = ((sphereMeasure (n + 1)).real univ)⁻¹ •
      ckCoordinates (cliffordCauchyTransform (cliffordCoordinates f)) (x₀, x) := by
  simp only [ckCoordinates, cliffordCauchyTransform, LinearEquiv.apply_symm_apply, ← integral_smul]
  congr 1
  funext y
  rw [cauchyKernelE, smul_mul_assoc, map_smul, ← cliffordMulCoord_apply, Prod.mk_sub_mk, sub_zero]
  rfl

theorem limit_value_pos {a : ℝ} (ha : a ≠ 0) (v S : EuclideanCliffordCoordinates n) :
    a⁻¹ • ((2⁻¹ * a) • v - S) = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-(2 / a) • S) := by
  rw [smul_sub, smul_smul, smul_smul, show a⁻¹ * (2⁻¹ * a) = 1 / 2 by field_simp,
    show (1 / 2 : ℝ) * -(2 / a) = -a⁻¹ by field_simp, neg_smul, sub_eq_add_neg]

theorem limit_value_neg {a : ℝ} (ha : a ≠ 0) (v S : EuclideanCliffordCoordinates n) :
    a⁻¹ • (-S - (2⁻¹ * a) • v) = -(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-(2 / a) • S) := by
  rw [smul_sub, smul_neg, smul_smul, smul_smul, show a⁻¹ * (2⁻¹ * a) = 1 / 2 by field_simp,
    show (1 / 2 : ℝ) * -(2 / a) = -a⁻¹ by field_simp, neg_smul, neg_smul]
  abel

/-- **The principal value of `𝓗 ∗ f`**: `∫_{|u|>ε} 𝓗(u)f(x − u) dV(u) → −(2/a_{m+1}) S(0, x)`, `n ≥ 1`. -/
theorem tendsto_hilbertKernel_conv (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint n) :
    Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint n | ε < euclideanNorm u},
        𝔈 (hilbertKernel n u * f (x - u))) (𝓝[>] 0)
      (𝓝 (-(2 / (sphereMeasure (n + 1)).real univ) •
        cliffordCauchySingular (cliffordCoordinates f) ((0 : ℝ), x))) := by
  obtain ⟨C, hC⟩ := exists_holderWith_one_of_contDiff (u := cliffordCoordinates f) hf hfc
  have hpv := (tendsto_setIntegral_cliffordCauchySingular hn hC one_pos hfc x).const_smul
    (-(2 / (sphereMeasure (n + 1)).real univ))
  refine hpv.congr' (Eventually.of_forall fun ε => ?_)
  rw [← integral_smul]
  refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_euclideanNorm)
    fun v _ => ?_
  simp only [hilbertKernel, smul_mul_assoc, map_smul, ← cliffordMulCoord_apply,
    coords_ckCauchyKernel_zero, map_neg, map_smul, neg_apply, smul_apply, smul_neg,
    smul_smul, cliffordCoordinates]
  rw [← neg_smul]
  congr 1
  ring

/-- **The Plemelj–Sokhotski formula for test functions** [BDeS05, §4.1, p. 6], `n ≥ 1`: for `f`
smooth with compact support, the principal value
`H[f](x) = lim_{ε→0+} ∫_{|u|>ε} 𝓗(u) f(x − u) dV(u)` exists, and the Cauchy transform
`C[f](x₀, x) = ∫ E(x₀, x − y) f(y) dV(y)` tends to `±½f(x) + ½H[f](x)` as `x₀ → 0±`. -/
theorem tendsto_cauchyTransform_plemelj (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint n) :
    ∃ h : EuclideanCliffordCoordinates n,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint n | ε < euclideanNorm u},
        𝔈 (hilbertKernel n u * f (x - u))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, 𝔈 (cauchyKernelE n (x₀, x - y) * f y)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) • 𝔈 (f x) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, 𝔈 (cauchyKernelE n (x₀, x - y) * f y)) (𝓝[<] 0)
        (𝓝 (-(1 / 2 : ℝ) • 𝔈 (f x) + (1 / 2 : ℝ) • h)) := by
  obtain ⟨C, hC⟩ := exists_holderWith_one_of_contDiff (u := cliffordCoordinates f) hf hfc
  have ha : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos n.succ_pos).ne'
  refine ⟨-(2 / (sphereMeasure (n + 1)).real univ) •
    cliffordCauchySingular (cliffordCoordinates f) ((0 : ℝ), x), ?_, ?_, ?_⟩
  · exact tendsto_hilbertKernel_conv hn hf hfc x
  · simp only [cauchyTransform_eq_ckCoordinates]
    have hlim := (tendsto_cliffordCauchyTransform_pos hn hC one_pos hfc x).const_smul
      ((sphereMeasure (n + 1)).real univ)⁻¹
    have hmap : Tendsto (fun x₀ : ℝ => ((x₀, x) : ℝ × EuclideanPoint n)) (𝓝[>] 0)
        (𝓝[{q : ℝ × EuclideanPoint n | 0 < q.1}] ((0 : ℝ), x)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto 0).mono_left
        nhdsWithin_le_nhds, Eventually.mono self_mem_nhdsWithin fun x₀ h => h⟩
    have := hlim.comp hmap
    rw [limit_value_pos ha] at this
    exact this
  · simp only [cauchyTransform_eq_ckCoordinates]
    have hlim := (tendsto_cliffordCauchyTransform_neg hn hC one_pos hfc x).const_smul
      ((sphereMeasure (n + 1)).real univ)⁻¹
    have hmap : Tendsto (fun x₀ : ℝ => ((x₀, x) : ℝ × EuclideanPoint n)) (𝓝[<] 0)
        (𝓝[{q : ℝ × EuclideanPoint n | q.1 < 0}] ((0 : ℝ), x)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto 0).mono_left
        nhdsWithin_le_nhds, Eventually.mono self_mem_nhdsWithin fun x₀ h => h⟩
    have := hlim.comp hmap
    rw [limit_value_neg ha] at this
    exact this


/-- **`E(0±, ·) = ±½δ + ½𝓗`** [BDeS05, §4.1, p. 5], on Clifford-valued test functions, `n ≥ 1`:
`⟨𝓗, Ψ⟩ = lim_{ε→0+} ∫_{|x|>ε} 𝓗(x)Ψ(x) dV(x)` exists and
`∫ E(x₀, x)Ψ(x) dV(x) → ±½Ψ(0) + ½⟨𝓗, Ψ⟩` as `x₀ → 0±`. -/
theorem tendsto_cauchyKernel_pairing (hn : 1 ≤ n) {Ψ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hΨ : CliffordSmooth Ψ) (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) :
    ∃ h : EuclideanCliffordCoordinates n,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint n | ε < euclideanNorm x},
        𝔈 (hilbertKernel n x * Ψ x)) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, 𝔈 (cauchyKernelE n (x₀, x) * Ψ x)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, 𝔈 (cauchyKernelE n (x₀, x) * Ψ x)) (𝓝[<] 0)
        (𝓝 (-(1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h)) := by
  have hf : CliffordSmooth fun y => Ψ (-y) := hΨ.comp contDiff_neg
  have hfc : HasCompactSupport (cliffordCoordinates fun y => Ψ (-y)) :=
    hΨc.comp_homeomorph (Homeomorph.neg _)
  obtain ⟨h, h1, h2, h3⟩ := tendsto_cauchyTransform_plemelj hn hf hfc 0
  have hE : ∀ x₀ : ℝ, ∫ y, 𝔈 (cauchyKernelE n (x₀, 0 - y) * Ψ (-y)) =
      ∫ x, 𝔈 (cauchyKernelE n (x₀, x) * Ψ x) := fun x₀ => by
    simp only [zero_sub]
    exact integral_neg_eq_self (fun x => 𝔈 (cauchyKernelE n (x₀, x) * Ψ x)) volume
  simp only [hE, neg_zero] at h2 h3
  refine ⟨h, h1.congr fun ε => ?_, h2, h3⟩
  simp only [zero_sub, neg_neg]

/-- `x ↦ E(x₀, g(x)) Ψ(x)` is integrable for `x₀ ≠ 0`, `g` continuous, `Ψ` a test function. -/
theorem integrable_cauchyKernelE_comp_mul {g : EuclideanPoint n → EuclideanPoint n}
    (hg : Continuous g) {Ψ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hΨ : CliffordSmooth Ψ) (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) {x₀ : ℝ}
    (hx₀ : x₀ ≠ 0) : Integrable fun x => 𝔈 (cauchyKernelE n (x₀, g x) * Ψ x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · have hk : Continuous fun x : EuclideanPoint n => 𝔈 (ckCauchyKernel n (x₀, g x)) := by
      refine continuousOn_ckCauchyKernel.comp_continuous (by fun_prop) fun x h => hx₀ ?_
      have := congrArg Prod.fst h
      simpa using this
    have e : (fun x => 𝔈 (cauchyKernelE n (x₀, g x) * Ψ x)) = fun x =>
        cliffordMulCoord n (((sphereMeasure (n + 1)).real univ)⁻¹ • 𝔈 (ckCauchyKernel n (x₀, g x)))
          (𝔈 (Ψ x)) := by
      funext x
      rw [← map_smul, cliffordMulCoord_apply]
      rfl
    have hΨ' : Continuous fun x => 𝔈 (Ψ x) := CliffordSmooth.continuous_cliffordCoordinates hΨ
    have hk' : Continuous fun x =>
        ((sphereMeasure (n + 1)).real univ)⁻¹ • 𝔈 (ckCauchyKernel n (x₀, g x)) := by
      fun_prop
    have hm : Continuous fun x => cliffordMulCoord n
        (((sphereMeasure (n + 1)).real univ)⁻¹ • 𝔈 (ckCauchyKernel n (x₀, g x))) :=
      (cliffordMulCoord n).continuous.comp hk'
    exact (hm.clm_apply hΨ').congr fun x => (congrFun e x).symm
  · refine hΨc.mono fun x hx h => hx ?_
    rw [cliffordCoordinates] at h
    dsimp only
    rw [(euclideanCliffordCoordinateEquiv n).map_eq_zero_iff.1 h, mul_zero, map_zero]

/-- `x ↦ E(x₀, x) Ψ(x)` is integrable for `x₀ ≠ 0`. -/
theorem integrable_cauchyKernelE_mul {Ψ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hΨ : CliffordSmooth Ψ) (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) {x₀ : ℝ}
    (hx₀ : x₀ ≠ 0) : Integrable fun x => 𝔈 (cauchyKernelE n (x₀, x) * Ψ x) :=
  integrable_cauchyKernelE_comp_mul continuous_id hΨ hΨc hx₀

/-- `y ↦ E(x₀, x − y) f(y)` is integrable for `x₀ ≠ 0`. -/
theorem integrable_cauchyKernelE_sub_mul {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) {x₀ : ℝ}
    (hx₀ : x₀ ≠ 0) (x : EuclideanPoint n) :
    Integrable fun y => 𝔈 (cauchyKernelE n (x₀, x - y) * f y) :=
  integrable_cauchyKernelE_comp_mul (continuous_const.sub continuous_id) hf hfc hx₀

/-- **The Poisson kernel** `P(x₀, u) = E(x₀, u) − E(−x₀, u) = (1/a_{m+1}) 2x₀/|x₀ + u|^{m+1}`. -/
theorem cauchyKernelE_sub_neg (x₀ : ℝ) (u : EuclideanPoint n) :
    cauchyKernelE n (x₀, u) - cauchyKernelE n (-x₀, u) =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * (2 * x₀ * (x₀ ^ 2 + euclideanNormSq u) ^
        (-((n : ℝ) + 1) / 2))) • (1 : EuclideanCliffordAlgebra n) := by
  rw [cauchyKernelE, cauchyKernelE, ← smul_sub, ckCauchyKernel_sub_neg, smul_smul]

/-- **The conjugate Poisson kernel** `Q(x₀, u) = E(x₀, u) + E(−x₀, u) = −(1/a_{m+1}) 2u/|x₀ + u|^{m+1}`. -/
theorem cauchyKernelE_add_neg (x₀ : ℝ) (u : EuclideanPoint n) :
    cauchyKernelE n (x₀, u) + cauchyKernelE n (-x₀, u) =
      (-(((sphereMeasure (n + 1)).real univ)⁻¹ * (2 * (x₀ ^ 2 + euclideanNormSq u) ^
        (-((n : ℝ) + 1) / 2)))) • CliffordAlgebra.ι (euclideanQuadraticForm n) u := by
  rw [cauchyKernelE, cauchyKernelE, ← smul_add, ckCauchyKernel_add_neg, smul_smul, ckSqNorm]
  congr 1
  ring

/-- **The Poisson kernel and its conjugate** [BDeS05, §4.1, pp. 5–6]: for
`P_{x₀}(x) = (1/a_{m+1}) 2x₀/|x₀ + x|^{m+1} = E(x₀, x) − E(−x₀, x)` and
`Q_{x₀}(x) = (1/a_{m+1}) 2x̄/|x₀ + x|^{m+1} = E(x₀, x) + E(−x₀, x)`, `n ≥ 1`,
`lim_{x₀→0±} P_{x₀} = ±δ` and `lim_{x₀→0±} Q_{x₀} = 𝓗`, on Clifford-valued test functions. -/
theorem tendsto_poisson_pairing (hn : 1 ≤ n) {Ψ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hΨ : CliffordSmooth Ψ) (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) :
    ∃ h : EuclideanCliffordCoordinates n,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint n | ε < euclideanNorm x},
        𝔈 (hilbertKernel n x * Ψ x)) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (n + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2))) • 𝔈 (Ψ x))
        (𝓝[>] 0) (𝓝 (𝔈 (Ψ 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (n + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2))) • 𝔈 (Ψ x))
        (𝓝[<] 0) (𝓝 (-𝔈 (Ψ 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, 𝔈 ((((sphereMeasure (n + 1)).real univ)⁻¹ *
          (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2))) •
            -CliffordAlgebra.ι (euclideanQuadraticForm n) x * Ψ x))
        (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, 𝔈 ((((sphereMeasure (n + 1)).real univ)⁻¹ *
          (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2))) •
            -CliffordAlgebra.ι (euclideanQuadraticForm n) x * Ψ x))
        (𝓝[<] 0) (𝓝 h) := by
  obtain ⟨h, h1, h2, h3⟩ := tendsto_cauchyKernel_pairing hn hΨ hΨc
  set F : ℝ → EuclideanCliffordCoordinates n := fun x₀ => ∫ x, 𝔈 (cauchyKernelE n (x₀, x) * Ψ x)
  have h2' : Tendsto (fun x₀ => F (-x₀)) (𝓝[<] 0) (𝓝 ((1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h)) := by
    have := h2.comp (tendsto_neg_nhdsLT_neg (a := (0 : ℝ)))
    simpa only [neg_zero, Function.comp_def] using this
  have h3' : Tendsto (fun x₀ => F (-x₀)) (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h)) := by
    have := h3.comp (tendsto_neg_nhdsGT_neg (a := (0 : ℝ)))
    simpa only [neg_zero, Function.comp_def] using this
  have hP : ∀ x₀ : ℝ, x₀ ≠ 0 → F x₀ - F (-x₀) = ∫ x, (((sphereMeasure (n + 1)).real univ)⁻¹ *
      (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2))) • 𝔈 (Ψ x) := by
    intro x₀ hx₀
    rw [← integral_sub (integrable_cauchyKernelE_mul hΨ hΨc hx₀)
      (integrable_cauchyKernelE_mul hΨ hΨc (neg_ne_zero.2 hx₀))]
    congr 1
    funext x
    rw [← map_sub, ← sub_mul, cauchyKernelE_sub_neg, smul_mul_assoc, one_mul, map_smul]
  have hQ : ∀ x₀ : ℝ, x₀ ≠ 0 → F x₀ + F (-x₀) = ∫ x, 𝔈 ((((sphereMeasure (n + 1)).real univ)⁻¹ *
      (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2))) •
        -CliffordAlgebra.ι (euclideanQuadraticForm n) x * Ψ x) := by
    intro x₀ hx₀
    rw [← integral_add (integrable_cauchyKernelE_mul hΨ hΨc hx₀)
      (integrable_cauchyKernelE_mul hΨ hΨc (neg_ne_zero.2 hx₀))]
    congr 1
    funext x
    rw [← map_add, ← add_mul, cauchyKernelE_add_neg, smul_neg, ← neg_smul]
  refine ⟨h, h1, ?_, ?_, ?_, ?_⟩
  · have := h2.sub h3'
    rw [show (1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h - (-(1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h) =
      𝔈 (Ψ 0) by module] at this
    exact this.congr' (Eventually.mono self_mem_nhdsWithin fun x₀ hx => hP x₀ (ne_of_gt hx))
  · have := h3.sub h2'
    rw [show -(1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h - ((1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h) =
      -𝔈 (Ψ 0) by module] at this
    exact this.congr' (Eventually.mono self_mem_nhdsWithin fun x₀ hx => hP x₀ (ne_of_lt hx))
  · have := h2.add h3'
    rw [show (1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h + (-(1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h) =
      h by module] at this
    exact this.congr' (Eventually.mono self_mem_nhdsWithin fun x₀ hx => hQ x₀ (ne_of_gt hx))
  · have := h3.add h2'
    rw [show -(1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h + ((1 / 2 : ℝ) • 𝔈 (Ψ 0) + (1 / 2 : ℝ) • h) =
      h by module] at this
    exact this.congr' (Eventually.mono self_mem_nhdsWithin fun x₀ hx => hQ x₀ (ne_of_lt hx))

/-! ## Powers of the Dirac operator on test functions -/

/-- `∂` keeps the support: `supp ∂f ⊆ supp f`. -/
theorem hasCompactSupport_cliffordCoordinates_smoothDirac
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : HasCompactSupport (cliffordCoordinates f)) :
    HasCompactSupport (cliffordCoordinates (smoothDirac f)) := by
  refine hf.mono' fun x hx => ?_
  by_contra hnot
  apply hx
  have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
  have hp : ∀ i, smoothPartial i f x = 0 := fun i => by
    have hc : Tendsto (fun t : ℝ => Function.update x i t) (𝓝 (x i)) (𝓝 x) := by
      have := ((continuous_const.update i continuous_id :
        Continuous fun t : ℝ => Function.update x i t).tendsto (x i))
      rwa [Function.update_eq_self] at this
    have hev' := hc.eventually hev
    simp only [smoothPartial]
    have : (fun s => deriv (fun t : ℝ => 𝔈 (f (Function.update x i t)) s) (x i)) = 0 := by
      funext s
      have hz : (fun t : ℝ => 𝔈 (f (Function.update x i t)) s) =ᶠ[𝓝 (x i)] fun _ => 0 :=
        hev'.mono fun t ht => by
          have := congrFun ht s
          simpa [cliffordCoordinates] using this
      rw [hz.deriv_eq, deriv_const]
      rfl
    rw [this, map_zero]
  simp [cliffordCoordinates, smoothDirac, hp]

theorem cliffordSmooth_smoothDirac_iterate {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (p : ℕ) : CliffordSmooth (smoothDirac^[p] f) := by
  induction p with
  | zero => exact hf
  | succ p ih => rw [Function.iterate_succ_apply']; exact ih.smoothDirac

theorem hasCompactSupport_smoothDirac_iterate {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : HasCompactSupport (cliffordCoordinates f)) (p : ℕ) :
    HasCompactSupport (cliffordCoordinates (smoothDirac^[p] f)) := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    rw [Function.iterate_succ_apply']; exact hasCompactSupport_cliffordCoordinates_smoothDirac ih

/-- `(−1)ᵖ∂ᵖφ`, `φ` a real test function, is a Clifford-valued test function. -/
theorem cliffordSmooth_diracPow_smul_one {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (p : ℕ) :
    CliffordSmooth (fun x => (-1 : ℝ) ^ p • smoothDirac^[p]
      (fun y => φ y • (1 : EuclideanCliffordAlgebra n)) x) ∧
    HasCompactSupport (cliffordCoordinates fun x => (-1 : ℝ) ^ p • smoothDirac^[p]
      (fun y => φ y • (1 : EuclideanCliffordAlgebra n)) x) := by
  have e1 : (fun x => 𝔈 (φ x • (1 : EuclideanCliffordAlgebra n))) = fun x => φ x • 𝔈 1 :=
    funext fun x => map_smul _ _ _
  have h1 : CliffordSmooth fun y => φ y • (1 : EuclideanCliffordAlgebra n) := by
    show ContDiff ℝ ∞ (fun x => 𝔈 (φ x • (1 : EuclideanCliffordAlgebra n)))
    rw [e1]
    exact hφ.smul contDiff_const
  have h1c : HasCompactSupport
      (cliffordCoordinates fun y => φ y • (1 : EuclideanCliffordAlgebra n)) := by
    show HasCompactSupport (fun x => 𝔈 (φ x • (1 : EuclideanCliffordAlgebra n)))
    rw [e1]
    exact hcs.smul_right
  set g := smoothDirac^[p] (fun y => φ y • (1 : EuclideanCliffordAlgebra n))
  have e2 : (fun x => 𝔈 ((-1 : ℝ) ^ p • g x)) = fun x => (-1 : ℝ) ^ p • 𝔈 (g x) :=
    funext fun x => map_smul (𝔈) ((-1 : ℝ) ^ p) (g x)
  refine ⟨?_, ?_⟩
  · have hg : ContDiff ℝ ∞ fun x => 𝔈 (g x) := cliffordSmooth_smoothDirac_iterate h1 p
    show ContDiff ℝ ∞ (fun x => 𝔈 ((-1 : ℝ) ^ p • g x))
    rw [e2]
    fun_prop
  · refine (hasCompactSupport_smoothDirac_iterate h1c p).mono fun x hx h => hx ?_
    simp only [cliffordCoordinates] at h ⊢
    rw [map_smul, h, smul_zero]




/-- **[BDeS05, Proposition 4.1]**, `n ≥ 1`: `E^{(p)}(0±, x) = lim_{x₀→0±} E(x₀, x)∂ᵖ =
±½∂ᵖδ(x) + ½𝓗∂ᵖ(x)`, on a real test function `φ`: `⟨E(x₀, ·)∂ᵖ, φ⟩ = (−1)ᵖ⟨E(x₀, ·), ∂ᵖφ⟩`,
`⟨∂ᵖδ, φ⟩ = (−1)ᵖ∂ᵖφ(0)` and `⟨𝓗∂ᵖ, φ⟩ = (−1)ᵖ⟨𝓗, ∂ᵖφ⟩`, the principal value. -/
theorem tendsto_cauchyKernel_diracPow (hn : 1 ≤ n) {φ : EuclideanPoint n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (p : ℕ) :
    ∃ h : EuclideanCliffordCoordinates n,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint n | ε < euclideanNorm x},
        𝔈 (hilbertKernel n x * ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra n)) x))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, 𝔈 (cauchyKernelE n (x₀, x) * ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra n)) x))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) • 𝔈 ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra n)) 0) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, 𝔈 (cauchyKernelE n (x₀, x) * ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra n)) x))) (𝓝[<] 0)
        (𝓝 (-(1 / 2 : ℝ) • 𝔈 ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra n)) 0) + (1 / 2 : ℝ) • h)) := by
  exact tendsto_cauchyKernel_pairing hn (cliffordSmooth_diracPow_smul_one hφ hcs p).1
    (cliffordSmooth_diracPow_smul_one hφ hcs p).2

/-! ## Scalar test functions: the Poisson kernels in coordinates -/

theorem cliffordSmooth_smul_one {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    CliffordSmooth fun y => φ y • (1 : EuclideanCliffordAlgebra n) := by
  have e1 : (fun x => 𝔈 (φ x • (1 : EuclideanCliffordAlgebra n))) = fun x => φ x • 𝔈 1 :=
    funext fun x => map_smul _ _ _
  show ContDiff ℝ ∞ (fun x => 𝔈 (φ x • (1 : EuclideanCliffordAlgebra n)))
  rw [e1]
  exact hφ.smul contDiff_const

theorem hasCompactSupport_smul_one {φ : EuclideanPoint n → ℝ} (hcs : HasCompactSupport φ) :
    HasCompactSupport (cliffordCoordinates fun y => φ y • (1 : EuclideanCliffordAlgebra n)) := by
  refine hcs.mono fun x hx h => hx ?_
  simp only [cliffordCoordinates]
  rw [h, zero_smul, map_zero]

theorem coords_ι_eq_sum (x : EuclideanPoint n) :
    𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x) =
      ∑ i, x i • 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) := by
  have hx : x = ∑ i, x i • standardBasisVector i := by
    funext k
    simp [standardBasisVector, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul]

/-- **`P_{x₀} → δ`** on a real test function [BDeS05, p. 5]:
`∫ (1/a_{m+1}) 2x₀(x₀² + |x|²)^{−(m+1)/2} ψ(x) dV(x) → ψ(0)` as `x₀ → 0+`, `n ≥ 1`. -/
theorem tendsto_poisson_scalar (hn : 1 ≤ n) {ψ : EuclideanPoint n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcs : HasCompactSupport ψ) :
    Tendsto (fun x₀ : ℝ => ∫ x, ((sphereMeasure (n + 1)).real univ)⁻¹ *
        (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2)) * ψ x) (𝓝[>] 0)
      (𝓝 (ψ 0)) := by
  obtain ⟨h, -, h2, -⟩ := tendsto_poisson_pairing hn (cliffordSmooth_smul_one hψ)
    (hasCompactSupport_smul_one hcs)
  have he : ∀ x₀ : ℝ, (∫ x, (((sphereMeasure (n + 1)).real univ)⁻¹ *
      (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2))) •
        𝔈 (ψ x • (1 : EuclideanCliffordAlgebra n))) =
      (∫ x, ((sphereMeasure (n + 1)).real univ)⁻¹ *
        (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2)) * ψ x) • 𝔈 1 := by
    intro x₀
    simp_rw [map_smul, smul_smul]
    exact integral_smul_const _ _
  simp only [he] at h2
  have hc := ((continuous_apply (∅ : Finset (Fin n))).tendsto _).comp h2
  simp only [Function.comp_def, Pi.smul_apply, map_smul, euclideanCliffordCoordinateEquiv_one,
    Pi.single_eq_same, smul_eq_mul, mul_one] at hc
  exact hc

/-- The integrand of `Q_{x₀}` on a scalar test function, in the basis vectors `eⱼ`. -/
theorem coords_conjPoisson_smul_one (c : ℝ) (x : EuclideanPoint n) (ψ : EuclideanPoint n → ℝ) :
    𝔈 (c • -CliffordAlgebra.ι (euclideanQuadraticForm n) x * (ψ x • (1 : EuclideanCliffordAlgebra n))) =
      ∑ j, (-(c * x j * ψ x)) • 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (standardBasisVector j)) := by
  rw [mul_smul_comm, mul_one, smul_smul, smul_neg, map_neg, map_smul, coords_ι_eq_sum,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

theorem coords_sum_smul_ι_singleton (c : Fin n → ℝ) (j : Fin n) :
    (∑ i, c i • 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))) {j} =
      c j := by
  classical
  simp only [euclideanCliffordCoordinateEquiv_ι_standardBasisVector, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, Finset.singleton_inj, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

/-- **`⟨𝓗, ψ⟩` in coordinates**: for a real test function `ψ`,
`∫_{|x|>ε} 𝓗(x)ψ(x) dV(x) → −(2/a_{m+1}) ∑ⱼ ⟨U_{−m}, ψ⟩ⱼ eⱼ`, `𝓗 = −(2/a_{m+1})U_{−m}`, `n ≥ 1`. -/
theorem tendsto_hilbertKernel_pairing_scalar (hn : 1 ≤ n) {ψ : EuclideanPoint n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint n | ε < euclideanNorm x},
        𝔈 (hilbertKernel n x * (ψ x • (1 : EuclideanCliffordAlgebra n)))) (𝓝[>] 0)
      (𝓝 (∑ j, (2 / (sphereMeasure (n + 1)).real univ *
        -radialFinitePartCoord n j (-(n : ℝ)) ψ) •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)))) := by
  have hn0 : 0 < n := hn
  set a := (sphereMeasure (n + 1)).real univ
  have hmeasA : ∀ ε : ℝ, MeasurableSet {y : EuclideanPoint n | ε < euclideanNorm y} := fun ε =>
    measurableSet_lt measurable_const measurable_euclideanNorm
  -- the scalar integrands
  set g : Fin n → EuclideanPoint n → ℝ := fun j y =>
    y j / euclideanNorm y * (euclideanNorm y ^ (-(n : ℝ)) * ψ y)
  have hgi : ∀ ε : ℝ, 0 < ε → ∀ j, IntegrableOn (g j) {y | ε < euclideanNorm y} := by
    intro ε hε j
    have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcs
    refine (hψi.norm.const_mul (ε ^ (-(n : ℝ)))).integrableOn.mono' ?_ ?_
    · exact (((measurable_pi_apply j).div measurable_euclideanNorm).mul
        ((measurable_euclideanNorm.pow_const _).mul hψ.continuous.measurable)).aestronglyMeasurable
    · refine (ae_restrict_iff' (hmeasA ε)).2 (Eventually.of_forall fun y hy => ?_)
      have hy' : ε < euclideanNorm y := hy
      have hpos : 0 < euclideanNorm y := hε.trans hy'
      simp only [g, norm_mul, Real.norm_eq_abs]
      have h1 : |y j / euclideanNorm y| ≤ 1 := by
        rw [abs_div, abs_of_pos hpos]
        exact div_le_one_of_le₀ (abs_apply_le_euclideanNorm y j) hpos.le
      have h2 : |euclideanNorm y ^ (-(n : ℝ))| ≤ ε ^ (-(n : ℝ)) := by
        rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
        exact Real.rpow_le_rpow_of_nonpos hε hy'.le (by simp)
      calc |y j / euclideanNorm y| * (|euclideanNorm y ^ (-(n : ℝ))| * |ψ y|)
          ≤ 1 * (ε ^ (-(n : ℝ)) * |ψ y|) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by positivity)
              zero_le_one
        _ = ε ^ (-(n : ℝ)) * ‖ψ y‖ := by rw [one_mul, Real.norm_eq_abs]
  -- the integrand in coordinates
  have hpt : ∀ ε : ℝ, ∀ x ∈ {x : EuclideanPoint n | ε < euclideanNorm x}, 0 < ε →
      𝔈 (hilbertKernel n x * (ψ x • (1 : EuclideanCliffordAlgebra n))) =
        ∑ j, (2 / a * -g j x) • 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
          (standardBasisVector j)) := by
    intro ε x hx hε
    have hpos : 0 < euclideanNorm x := hε.trans hx
    have hK : ckSqNorm (((0 : ℝ), x) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) =
        euclideanNorm x ^ (-(n : ℝ)) / euclideanNorm x := by
      rw [ckSqNorm, zero_pow two_ne_zero, zero_add, ← sq_euclideanNorm, ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le, ← Real.rpow_sub_one hpos.ne']
      congr 1; push_cast; ring
    have hH : hilbertKernel n x = (2 / a * (euclideanNorm x ^ (-(n : ℝ)) / euclideanNorm x)) •
        -CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
      rw [hilbertKernel, ckCauchyKernel_eq_smul_conj, ckParavectorConj, map_zero, zero_sub,
        smul_smul, hK]
    rw [hH, coords_conjPoisson_smul_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [g]
    field_simp
  have hint : ∀ ε : ℝ, 0 < ε → (∫ x in {x : EuclideanPoint n | ε < euclideanNorm x},
      𝔈 (hilbertKernel n x * (ψ x • (1 : EuclideanCliffordAlgebra n)))) =
        ∑ j, (2 / a * -∫ x in {x : EuclideanPoint n | ε < euclideanNorm x}, g j x) •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
    intro ε hε
    rw [setIntegral_congr_fun (hmeasA ε) fun x hx => hpt ε x hx hε, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul_const, integral_const_mul, integral_neg]
    · intro j _
      exact ((hgi ε hε j).neg.const_mul (2 / a)).smul_const _
  have hlim : Tendsto (fun ε : ℝ => ∑ j, (2 / a * -∫ x in {x : EuclideanPoint n | ε <
      euclideanNorm x}, g j x) • 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (standardBasisVector j))) (𝓝[>] 0)
      (𝓝 (∑ j, (2 / a * -radialFinitePartCoord n j (-(n : ℝ)) ψ) •
        𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)))) :=
    tendsto_finsetSum _ fun j _ =>
      ((((tendsto_setIntegral_coord_div_rpow_neg hn0 hψ hcs j).neg).const_mul _).smul_const _)
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε => (hint ε hε).symm)

/-- **`Q_{x₀} → 𝓗`** on a real test function, in coordinates [BDeS05, p. 5]:
`∫ xⱼ(x₀² + |x|²)^{−(m+1)/2} ψ(x) dV(x) → ⟨U_{−m}, ψ⟩ⱼ = lim_{ε→0+} ∫_{|x|>ε} (xⱼ/|x|^{m+1})ψ`
as `x₀ → 0+`, `n ≥ 1`. -/
theorem tendsto_conjPoisson_scalar (hn : 1 ≤ n) {ψ : EuclideanPoint n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcs : HasCompactSupport ψ) (j : Fin n) :
    Tendsto (fun x₀ : ℝ => ∫ x, x j * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2) * ψ x)
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord n j (-(n : ℝ)) ψ)) := by
  obtain ⟨h, h1, -, -, h4, -⟩ := tendsto_poisson_pairing hn (cliffordSmooth_smul_one hψ)
    (hasCompactSupport_smul_one hcs)
  have hh := tendsto_nhds_unique h1 (tendsto_hilbertKernel_pairing_scalar hn hψ hcs)
  subst hh
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos n.succ_pos).ne'
  have hfi : ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ i : Fin n, Integrable fun x : EuclideanPoint n =>
      x i * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2) * ψ x := by
    intro x₀ hx₀ i
    refine Continuous.integrable_of_hasCompactSupport ?_ hcs.mul_left
    have hc : Continuous fun x : EuclideanPoint n => x₀ ^ 2 + euclideanNormSq x := by
      unfold euclideanNormSq; fun_prop
    exact ((continuous_apply i).mul (hc.rpow_const fun x => Or.inl (by
      have := euclideanNormSq_nonneg x; positivity))).mul hψ.continuous
  have hQ : ∀ x₀ : ℝ, x₀ ≠ 0 → (∫ x, 𝔈 ((a⁻¹ * (2 * (x₀ ^ 2 + euclideanNormSq x) ^
      (-((n : ℝ) + 1) / 2))) • -CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        (ψ x • (1 : EuclideanCliffordAlgebra n)))) =
      ∑ i, (-(a⁻¹ * 2) * ∫ x, x i * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2) * ψ x) •
        𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) := by
    intro x₀ hx₀
    simp only [coords_conjPoisson_smul_one]
    rw [integral_finsetSum _ fun i _ => ((hfi x₀ hx₀ i).const_mul (-(a⁻¹ * 2))).smul_const _ |>.congr
      (Eventually.of_forall fun x => by simp only; congr 1; ring)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_const, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hc := (continuous_apply ({j} : Finset (Fin n))).tendsto _ |>.comp h4
  have hc' : Tendsto (fun x₀ : ℝ => -(a⁻¹ * 2) *
      ∫ x, x j * (x₀ ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2) * ψ x) (𝓝[>] 0)
      (𝓝 (2 / a * -radialFinitePartCoord n j (-(n : ℝ)) ψ)) := by
    rw [coords_sum_smul_ι_singleton] at hc
    refine hc.congr' (Eventually.mono self_mem_nhdsWithin fun x₀ hx₀ => ?_)
    simp only [Function.comp_apply]
    rw [hQ x₀ (ne_of_gt hx₀), coords_sum_smul_ι_singleton]
  have := hc'.const_mul (-(a / 2))
  convert this using 1
  · funext x₀; field_simp
  · field_simp


/-! ## [BDeS05, Corollaries 4.1–4.2] at `p = 1` -/

/-- `∂ⱼ(c + |x|²)^r = 2r xⱼ(c + |x|²)^{r−1}`, `c > 0`. -/
theorem coordDeriv_add_euclideanNormSq_rpow {c : ℝ} (hc : 0 < c) (r : ℝ) (j : Fin n)
    (x : EuclideanPoint n) :
    coordDeriv j (fun y => (c + euclideanNormSq y) ^ r) x =
      r * (c + euclideanNormSq x) ^ (r - 1) * (2 * x j) := by
  have hpos : 0 < c + euclideanNormSq x := by have := euclideanNormSq_nonneg x; linarith
  have h := ((hasFDerivAt_euclideanNormSq_sum x).const_add c).rpow_const (p := r)
    (Or.inl hpos.ne')
  rw [coordDeriv, h.fderiv]
  simp [Pi.single_apply]

theorem contDiff_add_euclideanNormSq_rpow {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ContDiff ℝ ∞ fun y : EuclideanPoint n => (c + euclideanNormSq y) ^ r := by
  have h1 : ContDiff ℝ ∞ fun y : EuclideanPoint n => c + euclideanNormSq y := by
    unfold euclideanNormSq; fun_prop
  exact h1.rpow_const_of_ne fun y => by have := euclideanNormSq_nonneg y; positivity

/-- **Integration by parts** against a test function: `∫ (∂ⱼf)φ = −∫ f ∂ⱼφ`, `f` smooth. -/
theorem integral_coordDeriv_mul {f φ : EuclideanPoint n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin n) :
    ∫ x, coordDeriv j f x * φ x = -∫ x, f x * coordDeriv j φ x := by
  have hfd : Continuous fun x => coordDeriv j f x := (contDiff_coordDeriv hf j).continuous
  have hφd : Continuous fun x => coordDeriv j φ x := (contDiff_coordDeriv hφ j).continuous
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := f) (g := φ) (v := Pi.single j 1)
    ((hfd.mul hφ.continuous).integrable_of_hasCompactSupport hcs.mul_left)
    ((hf.continuous.mul hφd).integrable_of_hasCompactSupport
      (hasCompactSupport_coordDeriv hcs j).mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcs.mul_left)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hφ.differentiable (by simp)) x)
  simp only [coordDeriv] at h ⊢
  rw [h, neg_neg]

/-- **[BDeS05, Corollary 4.1], `p = 1`, corrected**: `∂δ = lim_{ε→0+} P_ε∂ =
lim_{ε→0+} −((m + 1)/a_{m+1}) 2εx/|ε + x|^{m+3}`, in coordinates on a real test function:
`⟨∂δ, φ⟩ⱼ = −∂ⱼφ(0)`, `n ≥ 1`. -/
theorem tendsto_poisson_dirac (hn : 1 ≤ n) {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin n) :
    Tendsto (fun ε : ℝ => ∫ x, -(((n : ℝ) + 1) / (sphereMeasure (n + 1)).real univ) *
        (2 * ε * x j * (ε ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 3) / 2)) * φ x) (𝓝[>] 0)
      (𝓝 (-coordDeriv j φ 0)) := by
  have hP := (tendsto_poisson_scalar hn (contDiff_coordDeriv hφ j)
    (hasCompactSupport_coordDeriv hcs j)).neg
  refine hP.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  set a := (sphereMeasure (n + 1)).real univ
  have hd : ∀ x, coordDeriv j (fun y => a⁻¹ * (2 * ε * (ε ^ 2 + euclideanNormSq y) ^
      (-((n : ℝ) + 1) / 2))) x = -(((n : ℝ) + 1) / a) *
        (2 * ε * x j * (ε ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 3) / 2)) := fun x => by
    have h := coordDeriv_add_euclideanNormSq_rpow hε2 (-((n : ℝ) + 1) / 2) j x
    have hs : (fun y : EuclideanPoint n => a⁻¹ * (2 * ε * (ε ^ 2 + euclideanNormSq y) ^
        (-((n : ℝ) + 1) / 2))) = fun y : EuclideanPoint n =>
          (a⁻¹ * (2 * ε)) * (ε ^ 2 + euclideanNormSq y) ^ (-((n : ℝ) + 1) / 2) := by
      funext y; ring
    rw [hs, coordDeriv, fderiv_const_mul (((contDiff_add_euclideanNormSq_rpow hε2 _).differentiable
      (by simp)) x)]
    simp only [smul_apply, smul_eq_mul]
    rw [← coordDeriv, h, show -((n : ℝ) + 1) / 2 - 1 = -((n : ℝ) + 3) / 2 by ring]
    field_simp
  simp only [← hd]
  rw [integral_coordDeriv_mul (contDiff_const.mul (contDiff_const.mul
    (contDiff_add_euclideanNormSq_rpow hε2 _))) hφ hcs j]


/-- **[BDeS05, Corollary 4.1], `p = 1`, as printed**: `∂δ = lim_{ε→0+} ((m + 1)/a_{m+1})
2εx/|ε + x|^{m+3}` fails: this limit is `−∂δ`. For `φ(x) = x₁b(x)`, `b` a bump equal to `1` near
`0`, `∂₁φ(0) = 1`, and the printed integrals tend to `1`, not to `⟨∂δ, φ⟩₁ = −1`. -/
theorem exists_not_tendsto_poisson_dirac_printed (hn : 1 ≤ n) :
    ∃ φ : EuclideanPoint n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∃ j : Fin n,
      ¬Tendsto (fun ε : ℝ => ∫ x, (((n : ℝ) + 1) / (sphereMeasure (n + 1)).real univ) *
        (2 * ε * x j * (ε ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 3) / 2)) * φ x) (𝓝[>] 0)
        (𝓝 (-coordDeriv j φ 0)) := by
  let b : ContDiffBump (0 : EuclideanPoint n) := ⟨1, 2, one_pos, one_lt_two⟩
  set j : Fin n := ⟨0, hn⟩
  set φ : EuclideanPoint n → ℝ := fun x => x j * b x
  have hb : ContDiff ℝ ∞ (b : EuclideanPoint n → ℝ) := b.contDiff
  have hφ : ContDiff ℝ ∞ φ := (contDiff_apply ℝ (fun _ => ℝ) j).mul hb
  have hcs : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have h1 : coordDeriv j φ 0 = 1 := by
    have := congrFun (coordDeriv_coord_mul hb j j) 0
    simp only [φ] at this ⊢
    rw [this, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    simp
  refine ⟨φ, hφ, hcs, j, fun hpr => ?_⟩
  have hc := (tendsto_poisson_dirac hn hφ hcs j).neg
  have hc' : Tendsto (fun ε : ℝ => ∫ x, (((n : ℝ) + 1) / (sphereMeasure (n + 1)).real univ) *
      (2 * ε * x j * (ε ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 3) / 2)) * φ x) (𝓝[>] 0)
      (𝓝 (- -coordDeriv j φ 0)) := by
    refine hc.congr fun ε => ?_
    rw [← integral_neg]
    congr 1
    funext x
    ring
  have := tendsto_nhds_unique hpr hc'
  rw [h1] at this
  norm_num at this

/-- **[BDeS05, Corollary 4.2], `p = 1`**: `𝓗∂ = lim_{ε→0+} (2/a_{m+1})(mε² − |x|²)/|ε + x|^{m+3}`,
on a real test function, `⟨𝓗∂, φ⟩ = (4π/a_{m+1})⟨T*_{−m−1}, φ⟩`, `n ≥ 1`. -/
theorem tendsto_poisson_hilbertDirac (hn : 1 ≤ n) {φ : EuclideanPoint n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x, 2 / (sphereMeasure (n + 1)).real univ *
        (((n : ℝ) * ε ^ 2 - euclideanNormSq x) * (ε ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 3) / 2)) *
          φ x) (𝓝[>] 0)
      (𝓝 (4 * Real.pi / (sphereMeasure (n + 1)).real univ *
        normalizedRadialT n (-(n : ℝ) - 1) φ)) := by
  rw [(hilbertDirac_kernel hφ hcs).2.2]
  have hU := (neg_sum_radialFinitePartCoord_neg_coordDeriv hφ hcs)
  rw [neg_inj] at hU
  rw [← hU]
  set a := (sphereMeasure (n + 1)).real univ
  have hlim : Tendsto (fun ε : ℝ => -(2 / a) * ∑ j, ∫ x, x j *
      (ε ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 1) / 2) * coordDeriv j φ x) (𝓝[>] 0)
      (𝓝 (-(2 / a) * ∑ j, radialFinitePartCoord n j (-(n : ℝ)) (coordDeriv j φ))) :=
    (tendsto_finsetSum _ fun j _ => tendsto_conjPoisson_scalar hn (contDiff_coordDeriv hφ j)
      (hasCompactSupport_coordDeriv hcs j) j).const_mul _
  refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  set r : ℝ := -((n : ℝ) + 1) / 2
  have hK := contDiff_add_euclideanNormSq_rpow (n := n) hε2 r
  -- `∂ⱼ(xⱼK) `
  have hd : ∀ (j : Fin n) (x : EuclideanPoint n),
      coordDeriv j (fun y => y j * (ε ^ 2 + euclideanNormSq y) ^ r) x =
        (ε ^ 2 + euclideanNormSq x) ^ r +
          x j * (r * (ε ^ 2 + euclideanNormSq x) ^ (r - 1) * (2 * x j)) := fun j x => by
    rw [coordDeriv_coord_mul hK j j]
    dsimp only
    rw [coordDeriv_add_euclideanNormSq_rpow hε2]
    simp
  have hsum : ∀ x : EuclideanPoint n, 2 / a * (((n : ℝ) * ε ^ 2 - euclideanNormSq x) *
      (ε ^ 2 + euclideanNormSq x) ^ (-((n : ℝ) + 3) / 2)) =
        2 / a * ∑ j, coordDeriv j (fun y => y j * (ε ^ 2 + euclideanNormSq y) ^ r) x := by
    intro x
    have hpos : 0 < ε ^ 2 + euclideanNormSq x := by have := euclideanNormSq_nonneg x; linarith
    simp only [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hs : ∑ j, x j * (r * (ε ^ 2 + euclideanNormSq x) ^ (r - 1) * (2 * x j)) =
        2 * r * (ε ^ 2 + euclideanNormSq x) ^ (r - 1) * euclideanNormSq x := by
      rw [euclideanNormSq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hr : (ε ^ 2 + euclideanNormSq x) ^ r =
        (ε ^ 2 + euclideanNormSq x) * (ε ^ 2 + euclideanNormSq x) ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
    rw [hs, hr, show r - 1 = -((n : ℝ) + 3) / 2 by simp only [r]; ring]
    simp only [r]
    ring
  simp only [hsum, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  have hint : ∀ j : Fin n, Integrable fun x =>
      2 / a * (coordDeriv j (fun y => y j * (ε ^ 2 + euclideanNormSq y) ^ r) x * φ x) := by
    intro j
    exact (((contDiff_coordDeriv ((contDiff_apply ℝ (fun _ => ℝ) j).mul hK) j).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport hcs.mul_left).const_mul _
  rw [integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_coordDeriv_mul ((contDiff_apply ℝ (fun _ => ℝ) j).mul hK) hφ
    hcs j]
  simp only [mul_assoc]
  ring


/-! ## The `(p)`-Cauchy kernels -/

variable (n) in
/-- **The `(p)`-Cauchy kernel** `E^{(p)}(x₀, x) = E(x₀, x)∂ᵖ` [BDeS05, §4.2, p. 6], the Dirac operator
acting from the right `p` times: `E∂ᵖ = ∑_{l} ∂_{l_p} ⋯ ∂_{l_1}E e_{l_1} ⋯ e_{l_p}`, the sum over all
index sequences `l : Fin p → Fin n`. -/
def cauchyKernelDiracPow (p : ℕ) (y : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ l : Fin p → Fin n, ckIteratedDeriv (cauchyKernelE n) (fun k => ckSpatialDirection (l k)) y *
    (List.ofFn fun k => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector (l k))).prod

/-- **`E^{(p)}` is left monogenic in `ℝ^{m+1} ∖ {0}`** [BDeS05, §4.2, p. 6], w.r.t. `∂_{x₀} + ∂`. -/
theorem smoothCKMonogenicOnNhd_cauchyKernelDiracPow (p : ℕ) :
    SmoothCKMonogenicOnNhd (cauchyKernelDiracPow n p) {y | y ≠ 0} := by
  set c : (Fin p → Fin n) → EuclideanCliffordAlgebra n := fun l =>
    (List.ofFn fun k => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector (l k))).prod
  set G : (Fin p → Fin n) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun l =>
    ckIteratedDeriv (cauchyKernelE n) (fun k => ckSpatialDirection (l k))
  have hE : SmoothCKMonogenicOnNhd (cauchyKernelE n) {y | y ≠ 0} :=
    smoothCKMonogenicOnNhd_smul_ckCauchyKernel _
  have hG : ∀ l, SmoothCKMonogenicOnNhd (G l) {y | y ≠ 0} := fun l =>
    hE.ckIteratedDeriv isOpen_ne_zero_ck _
  have hGs : ∀ l, ContDiffOn ℝ ∞ (ckCoordinates (G l)) {y | y ≠ 0} := fun l =>
    ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_ne_zero_ck).1 (hG l)).1
  have hcoord : ckCoordinates (cauchyKernelDiracPow n p) =
      fun q => ∑ l, cliffordCoordinateMulRight (c l) (ckCoordinates (G l) q) := by
    funext q
    simp [cauchyKernelDiracPow, c, G, cliffordCoordinateMulRight_apply, ckCoordinates, map_sum]
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_ne_zero_ck).2 ⟨?_, fun q hq => ?_⟩
  · rw [hcoord]
    exact ContDiffOn.sum fun l _ => (cliffordCoordinateMulRight (c l)).contDiff.comp_contDiffOn
      (hGs l)
  · have hd : ∀ l ∈ (Finset.univ : Finset (Fin p → Fin n)),
        DifferentiableAt ℝ (ckCoordinates (G l)) q := fun l _ =>
      ((hGs l).contDiffAt (isOpen_ne_zero_ck.mem_nhds hq)).differentiableAt (by simp)
    have h := smoothCKDirac_sum_mul_const Finset.univ c hd
    simp only [Pi.zero_apply]
    rw [show cauchyKernelDiracPow n p = fun q => ∑ l, G l q * c l from rfl, h]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_ne_zero_ck).1 (hG l)).2 hq, Pi.zero_apply,
      zero_mul]


/-! ## `(∂_{x₀} + ∂)E^{(p)} = ∂ᵖδ` as distributions on `ℝ^{m+1}` -/

/-- Line derivatives of test functions commute. -/
theorem testFunction_lineDerivCLM_comm (v w : EuclideanPoint (n + 1))
    (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    (TestFunction.lineDerivCLM ℝ v
        (TestFunction.lineDerivCLM ℝ w φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
          𝓓(euclideanOpens (n + 1), ℝ)) =
      (TestFunction.lineDerivCLM ℝ w
        (TestFunction.lineDerivCLM ℝ v φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
          𝓓(euclideanOpens (n + 1), ℝ)) := by
  have hφ : ContDiff ℝ ∞ (φ : EuclideanPoint (n + 1) → ℝ) := φ.contDiff
  have h1 : ∀ (u : EuclideanPoint (n + 1)) (ψ : 𝓓(euclideanOpens (n + 1), ℝ)),
      ((TestFunction.lineDerivCLM ℝ u ψ : 𝓓(euclideanOpens (n + 1), ℝ)) :
        EuclideanPoint (n + 1) → ℝ) = fun x => lineDeriv ℝ (ψ : EuclideanPoint (n + 1) → ℝ) x u :=
      fun u ψ => by
    funext x
    simp only [TestFunction.lineDerivCLM_apply, le_top, ite_true]
  ext x
  rw [h1, h1, h1, h1]
  exact ClassicalAnalysis.lineDeriv_lineDeriv_comm hφ w v x

variable (n) in
/-- **The distributional Dirac operator from the right in the space variables**,
`T∂ = ∑ᵢ (∂ᵢT)eᵢ`, on `Cl_{0,n}`-valued distributions on `ℝ^{n+1}`. -/
def ckDistributionalSpatialRightDirac : CKDistribution n →L[ℝ] CKDistribution n :=
  ∑ i : Fin n, (Distribution.mapCLM (cliffordGeneratorRightCoordinateMap n i)).comp
    (Distribution.lineDerivCLM (standardBasisVector i.succ))

theorem cliffordGenerator_left_right_comm (i j : Fin n) (a : EuclideanCliffordCoordinates n) :
    cliffordGeneratorCoordinateMap n i (cliffordGeneratorRightCoordinateMap n j a) =
      cliffordGeneratorRightCoordinateMap n j (cliffordGeneratorCoordinateMap n i a) := by
  obtain ⟨b, rfl⟩ := (euclideanCliffordCoordinateEquiv n).surjective a
  simp [cliffordGeneratorCoordinateMap, cliffordGeneratorRightCoordinateMap, mul_assoc]

/-- **`∂_{x₀} + ∂` commutes with `∂` acting from the right.** -/
theorem ckDistributionalDirac_spatialRightDirac (T : CKDistribution n) :
    ckDistributionalDirac n (ckDistributionalSpatialRightDirac n T) =
      ckDistributionalSpatialRightDirac n (ckDistributionalDirac n T) := by
  ext φ : 1
  simp only [ckDistributionalDirac, ckDistributionalDiracWith, ckDistributionalSpatialRightDirac,
    add_apply, sum_apply, ContinuousLinearMap.comp_apply, map_add, map_sum,
    Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [testFunction_lineDerivCLM_comm (standardBasisVector 0)]
    simp only [map_neg, neg_neg]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [testFunction_lineDerivCLM_comm (standardBasisVector j.succ)]
    simp only [map_neg, neg_neg, cliffordGenerator_left_right_comm]

/-- **`(∂_{x₀} + ∂)E^{(p)} = ∂ᵖδ` in the sense of distributions** [BDeS05, §4.2, p. 6]: for the
fundamental solution `E` of `∂_{x₀} + ∂` (`ckFundamentalSolution`) and `E^{(p)} = E∂ᵖ`, the
distributional right Dirac operator applied `p` times, `(∂_{x₀} + ∂)E^{(p)} = δ∂ᵖ = ∂ᵖδ`. -/
theorem ckDistributionalDirac_cauchyKernelDiracPow (p : ℕ) :
    ckDistributionalDirac n ((ckDistributionalSpatialRightDirac n)^[p]
        (ckOfFun (ckFundamentalSolution n))) =
      (ckDistributionalSpatialRightDirac n)^[p] (ckDelta n) := by
  induction p with
  | zero => exact ckDistributionalDirac_ckFundamentalSolution
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckDistributionalDirac_spatialRightDirac, ih]


/-! ## The Hilbert transform commutes with the Dirac operator -/

theorem cliffordCoordinates_smul_one (g : EuclideanPoint n → ℝ) :
    cliffordCoordinates (fun z => g z • (1 : EuclideanCliffordAlgebra n)) = fun z => g z • 𝔈 1 :=
  funext fun _ => map_smul _ _ _

/-- **The singular part in the coordinates of `U_{−m}`**, scalar densities:
`S[g·1](0, x) = ∑ⱼ⟨U_{−m}, g(x − ·)⟩ⱼ eⱼ`. -/
theorem cliffordCauchySingular_smul_one (hn : 1 ≤ n) {g : EuclideanPoint n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x : EuclideanPoint n) :
    cliffordCauchySingular (fun z => g z • 𝔈 1) ((0 : ℝ), x) =
      ∑ j, radialFinitePartCoord n j (-(n : ℝ)) (fun y => g (x - y)) •
        𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
  have h1 := tendsto_hilbertKernel_conv hn (cliffordSmooth_smul_one hg) (hasCompactSupport_smul_one hc) x
  have hψ : ContDiff ℝ ∞ fun y => g (x - y) := hg.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport fun y => g (x - y) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have h2 := tendsto_hilbertKernel_pairing_scalar hn hψ hψc
  have e := tendsto_nhds_unique h1 h2
  rw [cliffordCoordinates_smul_one] at e
  have ha : (2 / (sphereMeasure (n + 1)).real univ) ≠ 0 :=
    div_ne_zero two_ne_zero (sphereMeasure_real_univ_pos n.succ_pos).ne'
  apply smul_right_injective _ (neg_ne_zero.2 ha)
  dsimp only
  rw [e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- The coordinates `⟨U_{−m}, w_A⟩ⱼ` of a coordinate-valued test function. -/
def radialFinitePartCoordVec (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanCliffordCoordinates n :=
  fun A => radialFinitePartCoord n j (-(n : ℝ)) (fun y => w y A)

theorem cauchySingularIntegrand_mulRight (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (c : EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) (y : EuclideanPoint n) :
    cauchySingularIntegrand (fun z => cliffordCoordinateMulRight c (u z)) p y =
      cliffordCoordinateMulRight c (cauchySingularIntegrand u p y) := by
  have hR : ∀ w, cliffordMulCoord n (ckVectorCoordCLM n y) (cliffordCoordinateMulRight c w) =
      cliffordCoordinateMulRight c (cliffordMulCoord n (ckVectorCoordCLM n y) w) := fun w => by
    obtain ⟨b, rfl⟩ := (𝔈).surjective w
    rw [ckVectorCoordCLM_apply, cliffordCoordinateMulRight_apply, LinearEquiv.symm_apply_apply,
      cliffordMulCoord_apply, cliffordMulCoord_apply, cliffordCoordinateMulRight_apply,
      LinearEquiv.symm_apply_apply, mul_assoc]
  have hs : cliffordCoordinateMulRight c (u (p.2 - y)) - (ball (0 : EuclideanPoint n) 1).indicator
      (fun _ => cliffordCoordinateMulRight c (u p.2)) y = cliffordCoordinateMulRight c
        (u (p.2 - y) - (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u p.2) y) := by
    by_cases hy : y ∈ ball (0 : EuclideanPoint n) 1
    · simp only [indicator_of_mem hy, map_sub]
    · simp only [indicator_of_notMem hy, sub_zero]
  unfold cauchySingularIntegrand
  rw [hs, hR, map_smul]

theorem cauchySingularIntegrand_sum {ι : Type*} (I : Finset ι)
    (u : ι → EuclideanPoint n → EuclideanCliffordCoordinates n) (p : ℝ × EuclideanPoint n)
    (y : EuclideanPoint n) :
    cauchySingularIntegrand (fun z => ∑ i ∈ I, u i z) p y =
      ∑ i ∈ I, cauchySingularIntegrand (u i) p y := by
  have h : (∑ i ∈ I, u i (p.2 - y)) - (ball (0 : EuclideanPoint n) 1).indicator
      (fun _ => ∑ i ∈ I, u i p.2) y =
        ∑ i ∈ I, (u i (p.2 - y) - (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u i p.2) y) := by
    by_cases hy : y ∈ ball (0 : EuclideanPoint n) 1
    · simp only [indicator_of_mem hy, Finset.sum_sub_distrib]
    · simp only [indicator_of_notMem hy, sub_zero]
  unfold cauchySingularIntegrand
  rw [h, map_sum, Finset.smul_sum]

/-- **The singular part through `U_{−m}`**: for a smooth compactly supported coordinate-valued `u`,
`S[u](0, x) = ∑ⱼ eⱼ⟨U_{−m}, u(x − ·)⟩ⱼ`, `n ≥ 1`. -/
theorem cliffordCauchySingular_eq_sum (hn : 1 ≤ n) {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (x : EuclideanPoint n) :
    cliffordCauchySingular u ((0 : ℝ), x) =
      ∑ j, cliffordGeneratorCoordinateMap n j (radialFinitePartCoordVec j fun y => u (x - y)) := by
  classical
  set E : Finset (Fin n) → EuclideanCliffordAlgebra n := fun A => (𝔈).symm (Pi.single A 1)
  set g : Finset (Fin n) → EuclideanPoint n → ℝ := fun A z => u z A
  have hg : ∀ A, ContDiff ℝ ∞ (g A) := fun A => (contDiff_apply ℝ (fun _ => ℝ) A).comp hu
  have hgc : ∀ A, HasCompactSupport (g A) := fun A =>
    hc.comp_left (g := fun v : EuclideanCliffordCoordinates n => v A) rfl
  have hdec : u = fun z => ∑ A, cliffordCoordinateMulRight (E A) (g A z • 𝔈 1) := by
    funext z
    conv_lhs => rw [← Finset.univ_sum_single (u z)]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [E, g, cliffordCoordinateMulRight_apply, map_smul, LinearEquiv.symm_apply_apply,
      one_mul, LinearEquiv.apply_symm_apply]
    funext B
    simp [Pi.single_apply]
  have hint : ∀ A, Integrable (cauchySingularIntegrand (fun z => g A z • 𝔈 1) ((0 : ℝ), x)) :=
    fun A => by
      obtain ⟨C, hC⟩ := exists_holderWith_one_of_contDiff (u := fun z => g A z • 𝔈 1)
        ((hg A).smul contDiff_const) (hgc A).smul_right
      exact integrable_cauchySingularIntegrand hn hC one_pos (hgc A).smul_right _
  conv_lhs => rw [hdec, cliffordCauchySingular]
  simp only [cauchySingularIntegrand_sum, cauchySingularIntegrand_mulRight]
  rw [integral_finsetSum _ fun A _ => (cliffordCoordinateMulRight (E A)).integrable_comp (hint A)]
  simp only [ContinuousLinearMap.integral_comp_comm _ (hint _)]
  simp only [show ∀ A, ∫ y, cauchySingularIntegrand (fun z => g A z • 𝔈 1) ((0 : ℝ), x) y =
    cliffordCauchySingular (fun z => g A z • 𝔈 1) ((0 : ℝ), x) from fun A => rfl,
    cliffordCauchySingular_smul_one hn (hg _) (hgc _), map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : (radialFinitePartCoordVec j fun y => u (x - y)) =
      ∑ A, radialFinitePartCoord n j (-(n : ℝ)) (fun y => g A (x - y)) • Pi.single A 1 := by
    conv_lhs => rw [← Finset.univ_sum_single (radialFinitePartCoordVec j fun y => u (x - y))]
    refine Finset.sum_congr rfl fun A _ => ?_
    funext B
    simp [radialFinitePartCoordVec, g, Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_smul]
  congr 1
  rw [cliffordCoordinateMulRight_apply, show (Pi.single A 1 : EuclideanCliffordCoordinates n) =
    𝔈 (E A) by simp [E]]
  simp [cliffordGeneratorCoordinateMap, cliffordCoordinateMap_apply]


theorem update_sub_self (x : EuclideanPoint n) (i : Fin n) (t : ℝ) :
    Function.update x i t - x = Pi.single i (t - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **Differentiation under the singular integral**: `∂ᵢS[u](0, x) = S[∂ᵢu](0, x)`, along the
coordinate `xᵢ`, for `u` smooth with compact support, `n ≥ 1`. -/
theorem hasDerivAt_cliffordCauchySingular (hn : 1 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t => cliffordCauchySingular u ((0 : ℝ), Function.update x i t))
      (cliffordCauchySingular (fun z => fderiv ℝ u z (Pi.single i 1)) ((0 : ℝ), x)) (x i) := by
  set u' : EuclideanPoint n → EuclideanCliffordCoordinates n := fun z => fderiv ℝ u z (Pi.single i 1)
  have hu' : ContDiff ℝ ∞ u' := (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport u' :=
    HasCompactSupport.mono (hc.fderiv (𝕜 := ℝ)) fun z hz h0 => hz (by simp [u', h0])
  obtain ⟨C, hC⟩ := exists_holderWith_one_of_contDiff hu hc
  obtain ⟨C', hC'⟩ := exists_holderWith_one_of_contDiff hu' hc'
  obtain ⟨R, B, hR, hB⟩ := exists_radius_bound_of_holderWith hC' one_pos hc'
  have hupd : ∀ t ∈ Metric.ball (x i) 1, ‖Function.update x i t - x‖ ≤ 1 := fun t ht => by
    rw [update_sub_self, Pi.norm_single]
    exact (Metric.mem_ball.1 ht).le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x i)
    (s := Metric.ball (x i) 1)
    (F := fun t y => cauchySingularIntegrand u ((0 : ℝ), Function.update x i t) y)
    (F' := fun t y => cauchySingularIntegrand u' ((0 : ℝ), Function.update x i t) y)
    (bound := (closedBall (0 : EuclideanPoint n) (max R 0 + ‖x‖ + 2)).indicator
        (fun y => ‖cliffordMulCoord n‖ * ‖ckVectorCoordCLM n‖ *
          ((C' : ℝ) * ‖y‖ ^ (((1 : ℝ≥0) : ℝ) - n) + B)))
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => aestronglyMeasurable_cauchySingularIntegrand hu.continuous _)
    (integrable_cauchySingularIntegrand hn hC one_pos hc _)
    (aestronglyMeasurable_cauchySingularIntegrand hu'.continuous _)
    (Eventually.of_forall fun y t ht => by
      have := norm_cauchySingularIntegrand_le_indicator hC' hR hB x
        (p := ((0 : ℝ), Function.update x i t)) (hupd t ht) y
      exact this.trans_eq rfl)
    (integrable_cauchySingularBound hn one_pos _ _ _ _)
    (Eventually.of_forall fun y t _ => by
      have hd : ∀ z, HasFDerivAt u (fderiv ℝ u z) z := fun z =>
        ((hu.differentiable (by simp)) z).hasFDerivAt
      have h1 : HasDerivAt (fun t => u (Function.update x i t - y)) (u' (Function.update x i t - y))
          t := by
        exact (hd _).comp_hasDerivAt t ((hasDerivAt_update x i t).sub_const y)
      have h2 : HasDerivAt (fun t => u (Function.update x i t)) (u' (Function.update x i t)) t := by
        exact (hd _).comp_hasDerivAt t (hasDerivAt_update x i t)
      have h3 := (h1.sub (h2.const_smul ((ball (0 : EuclideanPoint n) 1).indicator (fun _ => (1 : ℝ)) y)))
      have h4 := (((cliffordMulCoord n (ckVectorCoordCLM n y)).hasFDerivAt.comp_hasDerivAt t h3).const_smul
        (ckSqNorm (((0 : ℝ), y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2)))
      convert h4 using 1
      · funext s
        simp only [cauchySingularIntegrand]
        congr 2
        by_cases hy : y ∈ ball (0 : EuclideanPoint n) 1 <;> simp [indicator, hy]
      · simp only [cauchySingularIntegrand]
        congr 2
        by_cases hy : y ∈ ball (0 : EuclideanPoint n) 1 <;> simp [indicator, hy])
  have h2 := h.2
  simp only [Function.update_eq_self] at h2
  exact h2

theorem radialFinitePartCoord_const_mul {m : ℕ} {g : EuclideanPoint m → ℝ} (hg : ContDiff ℝ ∞ g)
    (j : Fin m) (s c : ℝ) :
    radialFinitePartCoord m j s (fun y => c * g y) = c * radialFinitePartCoord m j s g := by
  have h : sphereIntegralRadialCoord m j (fun y => c * g y) =
      fun r => c * sphereIntegralRadialCoord m j g r := by
    funext r
    simp only [sphereIntegralRadialCoord, ← integral_const_mul]
    congr 1; funext w; ring
  simp only [radialFinitePartCoord]
  rw [h, ClassicalAnalysis.finitePart_const_mul (contDiff_sphereIntegralRadialCoord hg j)]

/-- `⟨U_{−m}, ·⟩ⱼ` commutes with linear maps of the coordinates and with finite sums. -/
theorem radialFinitePartCoordVec_sum_clm {ι : Type*} (I : Finset ι)
    (P : ι → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    {w : ι → EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hwc : ∀ i, HasCompactSupport (w i)) (k : Fin n) :
    radialFinitePartCoordVec k (fun y => ∑ i ∈ I, P i (w i y)) =
      ∑ i ∈ I, P i (radialFinitePartCoordVec k (w i)) := by
  classical
  have hexp : ∀ (Q : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
      (v : EuclideanCliffordCoordinates n) (A : Finset (Fin n)),
      Q v A = ∑ B, Q (Pi.single B 1) A * v B := fun Q v A => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    simp only [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [show (Pi.single B (v B) : EuclideanCliffordCoordinates n) = v B • Pi.single B 1 by
      funext C; simp [Pi.single_apply], map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hs : ∀ l : ℕ, -(n : ℝ) + n - 1 ≠ -((2 * l + 2 : ℕ) : ℝ) := fun l h => by
    push_cast at h; linarith [show (0 : ℝ) ≤ l from l.cast_nonneg]
  have hsm : ∀ i B, ContDiff ℝ ∞ fun y => w i y B := fun i B =>
    (contDiff_apply ℝ (fun _ => ℝ) B).comp (hw i)
  have hsc : ∀ i B, HasCompactSupport fun y => w i y B := fun i B =>
    (hwc i).comp_left (g := fun v : EuclideanCliffordCoordinates n => v B) rfl
  funext A
  simp only [radialFinitePartCoordVec, Finset.sum_apply]
  have hf : (fun y => ∑ i ∈ I, P i (w i y) A) =
      fun y => ∑ i ∈ I, ∑ B, P i (Pi.single B 1) A * w i y B :=
    funext fun y => Finset.sum_congr rfl fun i _ => hexp _ _ A
  rw [hf, Finset.sum_congr rfl fun i _ => hexp (P i) _ A,
    radialFinitePartCoord_finsetSum (f := fun i y => ∑ B, P i (Pi.single B 1) A * w i y B) _
      (fun i _ => ContDiff.sum fun B _ => contDiff_const.mul (hsm i B))
      (fun i _ => hasCompactSupport_finsetSum_euclidean _ fun B _ => (hsc i B).mul_left) k hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [radialFinitePartCoord_finsetSum (f := fun B y => P i (Pi.single B 1) A * w i y B) _
    (fun B _ => contDiff_const.mul (hsm i B)) (fun B _ => (hsc i B).mul_left) k hs]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [radialFinitePartCoord_const_mul (hsm i B)]
  rfl

variable (n) in
/-- **The Hilbert transform** `H[f](x) = (2/a_{m+1}) Pv ∫ ū/|u|^{m+1} f(x − u) dV(u)`, through the
singular part, `= −(2/a_{m+1}) S(0, x)` (`tendsto_hilbertKernel_conv`). -/
def hilbertTransform (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (-(2 / (sphereMeasure (n + 1)).real univ) •
    cliffordCauchySingular (cliffordCoordinates f) ((0 : ℝ), x))

/-- **[BDeS05, §4.2, p. 7]: `H[∂f] = ∂H[f]`**, for Clifford-valued test functions, `n ≥ 1`. -/
theorem smoothDirac_hilbertTransform (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) :
    smoothDirac (hilbertTransform n f) = hilbertTransform n (smoothDirac f) := by
  classical
  funext x
  set c : ℝ := -(2 / (sphereMeasure (n + 1)).real univ)
  set u : EuclideanPoint n → EuclideanCliffordCoordinates n := cliffordCoordinates f
  set u' : Fin n → EuclideanPoint n → EuclideanCliffordCoordinates n :=
    fun i z => fderiv ℝ u z (Pi.single i 1)
  have hu' : ∀ i, ContDiff ℝ ∞ (u' i) := fun i =>
    (ContDiff.fderiv_right hf (m := ∞) (by simp)).clm_apply contDiff_const
  have hc' : ∀ i, HasCompactSupport (u' i) := fun i =>
    HasCompactSupport.mono (hfc.fderiv (𝕜 := ℝ)) fun z hz h0 => hz (by simp [u', h0])
  set V : Fin n → Fin n → EuclideanCliffordCoordinates n := fun k i =>
    radialFinitePartCoordVec k fun y => u' i (x - y)
  -- the partial derivatives of `H[f]`
  have hpart : ∀ i, smoothPartial i (hilbertTransform n f) x =
      (𝔈).symm (c • cliffordCauchySingular (u' i) ((0 : ℝ), x)) := fun i => by
    have hd := (hasDerivAt_cliffordCauchySingular hn hf hfc x i).const_smul c
    simp only [smoothPartial, hilbertTransform, LinearEquiv.apply_symm_apply]
    congr 1
    funext s
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).hasFDerivAt.comp_hasDerivAt
      _ hd).deriv
  -- the coordinates of `∂f`
  have hDf : cliffordCoordinates (smoothDirac f) =
      fun z => ∑ i, cliffordGeneratorCoordinateMap n i (u' i z) := by
    funext z
    simp only [cliffordCoordinates, smoothDirac, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smoothPartial_eq_fderiv i ((hf.differentiable (by simp)) z), cliffordGeneratorCoordinateMap,
      show u' i z = 𝔈 ((𝔈).symm (u' i z)) by simp, cliffordCoordinateMap_apply]
    simp only [u', u, smul_eq_mul, LinearMap.mulLeft_apply]
    rfl
  -- the bivector symmetry of `V`
  have hV : ∀ k i, V k i = V i k := fun k i => by
    funext A
    simp only [V, radialFinitePartCoordVec]
    set φA : EuclideanPoint n → ℝ := fun y => u (x - y) A
    have hφA : ContDiff ℝ ∞ φA :=
      ((contDiff_apply ℝ (fun _ => ℝ) A).comp hf).comp (contDiff_const.sub contDiff_id)
    have hder : ∀ j, (fun y => u' j (x - y) A) = fun y => -coordDeriv j φA y := fun j => by
      funext y
      have hd : HasFDerivAt u (fderiv ℝ u (x - y)) (x - y) :=
        ((hf.differentiable (by simp)) _).hasFDerivAt
      have hsub : HasFDerivAt (fun y : EuclideanPoint n => x - y)
          (-ContinuousLinearMap.id ℝ (EuclideanPoint n)) y := (hasFDerivAt_id y).const_sub x
      have h4 : HasFDerivAt φA ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Finset (Fin n) => ℝ) A).comp ((fderiv ℝ u (x - y)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanPoint n)))) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) A).hasFDerivAt.comp y
          (hd.comp y hsub)
      rw [coordDeriv, h4.fderiv]
      simp [u']
    rw [hder, hder]
    have hneg : ∀ (j l : Fin n), radialFinitePartCoord n j (-(n : ℝ)) (fun y => -coordDeriv l φA y) =
        -radialFinitePartCoord n j (-(n : ℝ)) (coordDeriv l φA) := fun j l => by
      have := radialFinitePartCoord_const_mul (contDiff_coordDeriv hφA l) j (-(n : ℝ)) (-1)
      simp only [neg_one_mul] at this
      exact this
    rw [hneg, hneg, radialFinitePartCoord_coordDeriv_comm hφA i k]
  -- the two sides through `U_{−m}`
  have hS : ∀ i, cliffordCauchySingular (u' i) ((0 : ℝ), x) =
      ∑ k, cliffordGeneratorCoordinateMap n k (V k i) := fun i =>
    cliffordCauchySingular_eq_sum hn (hu' i) (hc' i) x
  -- assemble
  have hDsm : ContDiff ℝ ∞ (cliffordCoordinates (smoothDirac f)) := hf.smoothDirac
  have hDc : HasCompactSupport (cliffordCoordinates (smoothDirac f)) :=
    hasCompactSupport_cliffordCoordinates_smoothDirac hfc
  apply (𝔈).injective
  have hVsum : ∀ k, radialFinitePartCoordVec k (fun y => cliffordCoordinates (smoothDirac f) (x - y)) =
      ∑ i, cliffordGeneratorCoordinateMap n i (V k i) := fun k => by
    have e : (fun y => cliffordCoordinates (smoothDirac f) (x - y)) =
        fun y => ∑ i, cliffordGeneratorCoordinateMap n i (u' i (x - y)) := by
      funext y; rw [hDf]
    rw [e]
    exact radialFinitePartCoordVec_sum_clm Finset.univ _ (fun i => (hu' i).comp
      (contDiff_const.sub contDiff_id)) (fun i => (hc' i).comp_homeomorph (Homeomorph.subLeft x)) k
  have hR : 𝔈 (hilbertTransform n (smoothDirac f) x) =
      c • ∑ k, cliffordGeneratorCoordinateMap n k (∑ i, cliffordGeneratorCoordinateMap n i (V k i)) := by
    rw [hilbertTransform, LinearEquiv.apply_symm_apply, cliffordCauchySingular_eq_sum hn hDsm hDc x]
    simp only [hVsum]
    rfl
  have hL : 𝔈 (smoothDirac (hilbertTransform n f) x) =
      c • ∑ i, cliffordGeneratorCoordinateMap n i (∑ k, cliffordGeneratorCoordinateMap n k (V k i)) := by
    rw [Finset.smul_sum]
    simp only [smoothDirac, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have key : ∀ w, 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        (𝔈).symm w) = cliffordGeneratorCoordinateMap n i w := fun w => by
      rw [cliffordGeneratorCoordinateMap, show w = 𝔈 ((𝔈).symm w) by simp,
        cliffordCoordinateMap_apply]
      simp
    rw [hpart, hS, smul_eq_mul, key, map_smul, map_sum]
  rw [hL, hR]
  refine congrArg (c • ·) ?_
  simp only [map_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hV b a]


/-- **`(iω)² = 1`**, the symbol of `H² = 1`: `(iω)² = i²ω² = (−1)(−1)`. -/
theorem iVec_unitDirection_mul_self {x : EuclideanPoint n} (hx : x ≠ 0) :
    iVec (unitDirection x) * iVec (unitDirection x) = 1 := by
  rw [iVec_mul_self, euclideanNormSq_unitDirection hx, Complex.ofReal_one, one_smul]


/-- **`H[f]` is the principal value** `H[f](x) = lim_{ε→0+} ∫_{|u|>ε} 𝓗(u)f(x − u) dV(u)`. -/
theorem tendsto_hilbertTransform (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint n) :
    Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint n | ε < euclideanNorm u},
        𝔈 (hilbertKernel n u * f (x - u))) (𝓝[>] 0) (𝓝 (𝔈 (hilbertTransform n f x))) := by
  simpa [hilbertTransform] using tendsto_hilbertKernel_conv hn hf hfc x

end CliffordAnalysis
