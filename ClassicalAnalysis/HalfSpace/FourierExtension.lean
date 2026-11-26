/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.Plancherel
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Poisson–Fourier extension of an `L²` function to the upper half space

For `G ∈ L²(ℝⁿ; F)` (think of `G` as `f̂`), with `F` a complete complex inner product space,
`U(x, z) = 𝓕⁻(e^{−2π|ξ|z} G)(x)` (`halfSpaceExt`) on the upper half space `ℝⁿ × (0, ∞)`:

* `memLp_exp_smul` — `e^{−2π|ξ|z} G ∈ L²` for `z ≥ 0`;
* `memLp_halfSpaceExt`, `toLp_halfSpaceExt` — for `z > 0`, `U(·, z) ∈ L²` is the `L²` inverse
  Fourier transform of `e^{−2π|ξ|z} G` (which is then integrable, by Cauchy–Schwarz against
  `e^{−2π|ξ|z} ∈ L²`, `memLp_one_add_norm_mul_exp`);
* `integral_norm_sq_halfSpaceExt` — Plancherel, `∫ |U(x, z)|² dx = ∫ e^{−4π|ξ|z} |G(ξ)|² dξ`;
* `tendsto_halfSpaceExt` — the `L²` boundary limit `U(·, z) → 𝓕⁻ G` as `z → 0⁺`;
* `contDiffOn_halfSpaceExt`, `fderiv_halfSpaceExt` — `U` is `C¹` on the open half space, with
  derivative `𝓕⁻((2πi⟨ξ, v⟩ − 2π|ξ|t) e^{−2π|ξ|z} G)(x)` in the direction `(v, t)`
  (differentiation under the integral sign, `hasFDerivAt_halfSpaceExt`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology Real

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- For a finite-dimensional real space `E`, `(c, y) ↦ c.smulRight y` is continuous on
`(E →L[ℝ] ℂ) × F`. -/
theorem continuous_smulRight_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Continuous fun p : (E →L[ℝ] ℂ) × F => p.1.smulRight p.2 :=
  continuous_clm_apply.2 fun y => by
    simp only [ContinuousLinearMap.smulRight_apply]
    fun_prop

/-! ## Integrability of the exponential weights -/

/-- **`(1 + |ξ|) e^{−2π|ξ|z}` is square integrable for `z > 0`.** -/
theorem memLp_one_add_norm_mul_exp {z : ℝ} (hz : 0 < z) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) => (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z))) 2 := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) => (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z))) volume :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  set c := 4 * π * z with hc
  have hc0 : 0 < c := by positivity
  set k := n + 3
  set C := Real.exp c * k.factorial / c ^ k
  refine ((integrable_one_add_norm (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    (r := (n : ℝ) + 1) (by simp)).const_mul C).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  set a := 1 + ‖ξ‖ with ha
  have ha0 : 0 < a := by positivity
  have hexp : Real.exp (-(2 * π * ‖ξ‖ * z)) ^ 2 * Real.exp (c * a) = Real.exp c := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [ha, hc]; push_cast; ring
  have hkey := Real.pow_div_factorial_le_exp (x := c * a) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at hkey
  have hrpow : a ^ (-((n : ℝ) + 1)) = (a ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg ha0.le, ← Real.rpow_natCast]; push_cast; rfl
  rw [Real.norm_of_nonneg (by positivity), hrpow, le_mul_inv_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  calc ((a * Real.exp (-(2 * π * ‖ξ‖ * z))) ^ 2 * a ^ (n + 1)) * c ^ k
      = (c * a) ^ k * Real.exp (-(2 * π * ‖ξ‖ * z)) ^ 2 := by
        rw [mul_pow, show k = 2 + (n + 1) by omega]; ring_nf
    _ ≤ (Real.exp (c * a) * k.factorial) * Real.exp (-(2 * π * ‖ξ‖ * z)) ^ 2 := by gcongr
    _ = Real.exp c * k.factorial := by rw [← hexp]; ring

omit [InnerProductSpace ℂ F] in
/-- `(1 + |ξ|) e^{−2π|ξ|z} |G(ξ)|` is integrable for `G ∈ L²`, `z > 0` (Cauchy–Schwarz). -/
theorem integrable_one_add_norm_mul_exp_mul_norm {G : EuclideanSpace ℝ (Fin n) → F}
    (hG : MemLp G 2) {z : ℝ} (hz : 0 < z) :
    Integrable fun ξ => (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z)) * ‖G ξ‖ :=
  (memLp_one_add_norm_mul_exp hz).integrable_mul hG.norm

/-- **An admissible symbol** for the extension: `G` is a.e. strongly measurable and
`(1 + |ξ|) e^{−2π|ξ|z} |G(ξ)|` is integrable for every `z > 0`, so that `𝓕⁻(e^{−2π|ξ|z} G)` can be
differentiated under the integral sign. Every `G ∈ L²` is one (`MemLp.halfSpaceSymbol`), and so is
every locally integrable `G` of polynomial growth. -/
def HalfSpaceSymbol (G : EuclideanSpace ℝ (Fin n) → F) : Prop :=
  AEStronglyMeasurable G ∧ ∀ z : ℝ, 0 < z →
    Integrable fun ξ => (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z)) * ‖G ξ‖

omit [InnerProductSpace ℂ F] in
/-- **Every `G ∈ L²` is an admissible symbol** (Cauchy–Schwarz against `(1 + |ξ|)e^{−2π|ξ|z}`). -/
theorem _root_.MeasureTheory.MemLp.halfSpaceSymbol {G : EuclideanSpace ℝ (Fin n) → F}
    (hG : MemLp G 2) : HalfSpaceSymbol G :=
  ⟨hG.aestronglyMeasurable, fun _ hz => integrable_one_add_norm_mul_exp_mul_norm hG hz⟩

/-! ## The extension and its traces -/

/-- The Poisson–Fourier extension `U(x, z) = 𝓕⁻(e^{−2π|ξ|z} G)(x)` of `G` (think of `G` as `f̂`)
to the upper half space. -/
def halfSpaceExt (G : EuclideanSpace ℝ (Fin n) → F) (q : EuclideanSpace ℝ (Fin n) × ℝ) : F :=
  𝓕⁻ (fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) • G ξ) q.1

variable {G : EuclideanSpace ℝ (Fin n) → F}

/-- **`e^{−2π|ξ|z} G ∈ L²` for `G ∈ L²` and `z ≥ 0`.** -/
theorem memLp_exp_smul (hG : MemLp G 2) {z : ℝ} (hz : 0 ≤ z) :
    MemLp (fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ) 2 :=
  hG.of_le ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-(2 * Real.pi * ‖ξ‖ * z))).aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
        have := norm_nonneg ξ; have := Real.pi_pos
        rw [neg_nonpos]; positivity)))

/-- `e^{−2π|ξ|z} G` is integrable for an admissible symbol `G` and `z > 0`. -/
theorem HalfSpaceSymbol.integrable_exp_smul (hG : HalfSpaceSymbol G) {z : ℝ} (hz : 0 < z) :
    Integrable fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ :=
  (hG.2 z hz).mono' ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-(2 * Real.pi * ‖ξ‖ * z))).aestronglyMeasurable.smul hG.1)
    (Eventually.of_forall fun ξ => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := norm_nonneg ξ
      gcongr
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))

/-- `e^{−2π|ξ|z} G` is integrable for `G ∈ L²` and `z > 0`. -/
theorem integrable_exp_smul (hG : MemLp G 2) {z : ℝ} (hz : 0 < z) :
    Integrable fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ :=
  hG.halfSpaceSymbol.integrable_exp_smul hz

section L2

variable [CompleteSpace F]

/-- **For `z > 0`, `U(·, z)` is square integrable.** -/
theorem memLp_halfSpaceExt (hG : MemLp G 2) {z : ℝ} (hz : 0 < z) :
    MemLp (fun x => halfSpaceExt G (x, z)) 2 :=
  (Lp.memLp _).ae_eq
    (coeFn_fourierInv_toLp_ae_eq (integrable_exp_smul hG hz) (memLp_exp_smul hG hz.le))

/-- **For `z > 0`, `U(·, z)` is the `L²` inverse Fourier transform of `e^{−2π|ξ|z} G`.** -/
theorem toLp_halfSpaceExt (hG : MemLp G 2) {z : ℝ} (hz : 0 < z) :
    (memLp_halfSpaceExt hG hz).toLp _ = 𝓕⁻ ((memLp_exp_smul hG hz.le).toLp _) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_halfSpaceExt hG hz).coeFn_toLp,
    coeFn_fourierInv_toLp_ae_eq (integrable_exp_smul hG hz) (memLp_exp_smul hG hz.le)]
    with x h1 h2
  rw [h1, h2]
  rfl

/-- **Plancherel for the extension**: `∫ |U(x, z)|² dx = ∫ e^{−4π|ξ|z} |G(ξ)|² dξ` for `z > 0`. -/
theorem integral_norm_sq_halfSpaceExt (hG : MemLp G 2) {z : ℝ} (hz : 0 < z) :
    ∫ x, ‖halfSpaceExt G (x, z)‖ ^ 2 = ∫ ξ, Real.exp (-(4 * Real.pi * ‖ξ‖ * z)) * ‖G ξ‖ ^ 2 := by
  calc ∫ x, ‖halfSpaceExt G (x, z)‖ ^ 2 = ‖(memLp_halfSpaceExt hG hz).toLp _‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_halfSpaceExt hG hz).coeFn_toLp] with x hx
        rw [hx]
    _ = ‖(memLp_exp_smul hG hz.le).toLp _‖ ^ 2 := by
        rw [toLp_halfSpaceExt hG hz]
        exact congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ _ F).symm.norm_map _)
    _ = ∫ ξ, ‖Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_exp_smul hG hz.le).coeFn_toLp] with x hx
        rw [hx]
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-- **The `L²` boundary limit**: `U(·, z) → 𝓕⁻ G` in `L²` as `z → 0⁺`. -/
theorem tendsto_halfSpaceExt (hG : MemLp G 2) :
    Tendsto (fun z => ∫ x, ‖halfSpaceExt G (x, z) -
      ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : EuclideanSpace ℝ (Fin n) → F) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ z : ℝ, 0 < z →
      ∫ x, ‖halfSpaceExt G (x, z) -
          ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : EuclideanSpace ℝ (Fin n) → F) x‖ ^ 2 =
        ∫ ξ, ‖Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ - G ξ‖ ^ 2 := by
    intro z hz
    set A := (memLp_exp_smul hG hz.le).toLp _ - hG.toLp G
    have hA : 𝓕⁻ A = (memLp_halfSpaceExt hG hz).toLp _ - 𝓕⁻ (hG.toLp G) := by
      rw [toLp_halfSpaceExt hG hz]
      exact (Lp.fourierTransformₗᵢ _ F).symm.map_sub _ _
    calc ∫ x, ‖halfSpaceExt G (x, z) -
            ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : EuclideanSpace ℝ (Fin n) → F) x‖ ^ 2
        = ‖𝓕⁻ A‖ ^ 2 := by
          rw [L2_norm_sq_eq_integral (𝕜 := ℂ), hA]
          refine integral_congr_ae ?_
          filter_upwards [(memLp_halfSpaceExt hG hz).coeFn_toLp,
            Lp.coeFn_sub ((memLp_halfSpaceExt hG hz).toLp _) (𝓕⁻ (hG.toLp G))] with x h1 h2
          rw [h2, Pi.sub_apply, h1]
      _ = ‖A‖ ^ 2 := congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ _ F).symm.norm_map _)
      _ = _ := by
          rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
          refine integral_congr_ae ?_
          filter_upwards [(memLp_exp_smul hG hz.le).coeFn_toLp, hG.coeFn_toLp,
            Lp.coeFn_sub ((memLp_exp_smul hG hz.le).toLp _) (hG.toLp G)] with x h1 h2 h3
          rw [h3, Pi.sub_apply, h1, h2]
  have hlim : Tendsto (fun z => ∫ ξ, ‖Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ - G ξ‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (F := fun z ξ => ‖Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ - G ξ‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun ξ => ‖G ξ‖ ^ 2)
      (Eventually.of_forall fun z =>
        ((((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) =>
          Real.exp (-(2 * Real.pi * ‖ξ‖ * z))).aestronglyMeasurable.smul
            hG.aestronglyMeasurable).sub
          hG.aestronglyMeasurable).norm.pow 2))
      ?_ ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG) ?_
    · simpa using h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine Eventually.of_forall fun ξ => ?_
      have hz : (0 : ℝ) < z := hz
      have hsub : Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ - G ξ =
          (Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) - 1) • G ξ := by module
      have he : Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := norm_nonneg ξ; have := Real.pi_pos
        rw [neg_nonpos]; positivity)
      rw [Real.norm_of_nonneg (by positivity), hsub, norm_smul, mul_pow]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [Real.exp_pos (-(2 * Real.pi * ‖ξ‖ * z))]
    · refine Eventually.of_forall fun ξ => ?_
      have h := ((by fun_prop : Continuous fun z : ℝ =>
        ‖Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ - G ξ‖ ^ 2).tendsto 0)
      simp only [mul_zero, neg_zero, Real.exp_zero, one_smul, sub_self, norm_zero] at h
      rw [zero_pow two_ne_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun z hz => (key z hz).symm)

end L2

/-! ## Differentiability -/

/-- The phase `2πi⟨ξ, x⟩ − 2π|ξ|z` of `U`'s integrand, as a real-linear functional of `(x, z)`. -/
def halfSpaceExponent (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℂ :=
  (2 * π * Complex.I) •
      (Complex.ofRealCLM.comp ((innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ _ ℝ))) -
    (2 * π * ‖ξ‖) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ _ ℝ))

theorem halfSpaceExponent_apply (ξ : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    halfSpaceExponent ξ q =
      2 * Real.pi * Complex.I * (inner ℝ ξ q.1 : ℂ) - ((2 * Real.pi * ‖ξ‖ * q.2 : ℝ) : ℂ) := by
  simp [halfSpaceExponent]

theorem cexp_halfSpaceExponent (ξ : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    Complex.exp (halfSpaceExponent ξ q) =
      (𝐞 (inner ℝ ξ q.1) : ℂ) * (Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℂ) := by
  rw [halfSpaceExponent_apply, sub_eq_add_neg, Complex.exp_add, Real.fourierChar_apply,
    Complex.ofReal_exp]
  congr 1
  · congr 1; push_cast; ring
  · push_cast; ring_nf

theorem norm_cexp_halfSpaceExponent (ξ : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    ‖Complex.exp (halfSpaceExponent ξ q)‖ = Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) := by
  rw [cexp_halfSpaceExponent, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_halfSpaceExponent_le (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖halfSpaceExponent ξ‖ ≤ 4 * π * ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [halfSpaceExponent_apply]
  have h1 : |inner ℝ ξ q.1| ≤ ‖ξ‖ * ‖q‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_fst_le q)
  have h2 : |q.2| ≤ ‖q‖ := norm_snd_le q
  calc ‖2 * Real.pi * Complex.I * (inner ℝ ξ q.1 : ℂ) - ((2 * Real.pi * ‖ξ‖ * q.2 : ℝ) : ℂ)‖
      ≤ ‖2 * Real.pi * Complex.I * (inner ℝ ξ q.1 : ℂ)‖ + ‖((2 * Real.pi * ‖ξ‖ * q.2 : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 * π * |inner ℝ ξ q.1| + 2 * π * ‖ξ‖ * |q.2| := by
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_norm, mul_one]
        norm_num
    _ ≤ 2 * π * (‖ξ‖ * ‖q‖) + 2 * π * ‖ξ‖ * ‖q‖ := by gcongr
    _ = 4 * π * ‖ξ‖ * ‖q‖ := by ring

theorem continuous_cexp_halfSpaceExponent (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin n) => Complex.exp (halfSpaceExponent ξ q) := by
  simp only [halfSpaceExponent_apply]
  fun_prop

theorem continuous_halfSpaceExponent :
    Continuous (halfSpaceExponent (n := n)) :=
  continuous_clm_apply.2 fun q => by
    simp only [halfSpaceExponent_apply]
    fun_prop

theorem hasFDerivAt_cexp_halfSpaceExponent_smul (ξ : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × ℝ) (y : F) :
    HasFDerivAt (fun p => Complex.exp (halfSpaceExponent ξ p) • y)
      ((halfSpaceExponent ξ).smulRight (Complex.exp (halfSpaceExponent ξ q) • y)) q := by
  convert ((halfSpaceExponent ξ).hasFDerivAt (x := q)).cexp.smul_const y using 1
  refine ContinuousLinearMap.ext fun p => ?_
  simp [smul_smul, mul_comm]

theorem halfSpaceExt_eq_integral (G : EuclideanSpace ℝ (Fin n) → F)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    halfSpaceExt G q = ∫ ξ, Complex.exp (halfSpaceExponent ξ q) • G ξ := by
  simp only [halfSpaceExt, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [cexp_halfSpaceExponent, Circle.smul_def, mul_smul, Complex.coe_smul]

theorem aestronglyMeasurable_cexp_smul (hG : HalfSpaceSymbol G) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    AEStronglyMeasurable (fun ξ => Complex.exp (halfSpaceExponent ξ q) • G ξ) volume :=
  (continuous_cexp_halfSpaceExponent q).aestronglyMeasurable.smul hG.1

theorem aestronglyMeasurable_smulRight_cexp_smul (hG : HalfSpaceSymbol G)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    AEStronglyMeasurable (fun ξ => (halfSpaceExponent ξ).smulRight
      (Complex.exp (halfSpaceExponent ξ q) • G ξ)) volume :=
  continuous_smulRight_complex.comp_aestronglyMeasurable₂
    continuous_halfSpaceExponent.aestronglyMeasurable (aestronglyMeasurable_cexp_smul hG q)

theorem norm_smulRight_cexp_smul_le (ξ : EuclideanSpace ℝ (Fin n))
    {q : EuclideanSpace ℝ (Fin n) × ℝ} {ε : ℝ} (hε : ε ≤ q.2) (y : F) :
    ‖(halfSpaceExponent ξ).smulRight (Complex.exp (halfSpaceExponent ξ q) • y)‖ ≤
      4 * π * ((1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * ε)) * ‖y‖) := by
  have he : Real.exp (-(2 * π * ‖ξ‖ * q.2)) ≤ Real.exp (-(2 * π * ‖ξ‖ * ε)) := by
    gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul, norm_cexp_halfSpaceExponent]
  calc ‖halfSpaceExponent ξ p‖ * (Real.exp (-(2 * π * ‖ξ‖ * q.2)) * ‖y‖)
      ≤ (4 * π * ‖ξ‖ * ‖p‖) * (Real.exp (-(2 * π * ‖ξ‖ * ε)) * ‖y‖) := by
        gcongr
        exact ((halfSpaceExponent ξ).le_opNorm p).trans
          (by gcongr; exact norm_halfSpaceExponent_le ξ)
    _ ≤ (4 * π * (1 + ‖ξ‖) * ‖p‖) * (Real.exp (-(2 * π * ‖ξ‖ * ε)) * ‖y‖) := by
        gcongr; linarith
    _ = _ := by ring

/-- **Differentiation under the integral sign**: at `(x, z)` with `z > 0`, `U` has the derivative
`(v, t) ↦ ∫ (2πi⟨ξ, v⟩ − 2π|ξ|t) e^{2πi⟨ξ, x⟩ − 2π|ξ|z} G(ξ) dξ`. -/
theorem hasFDerivAt_halfSpaceExt (hG : HalfSpaceSymbol G) {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : 0 < q.2) :
    HasFDerivAt (halfSpaceExt G) (∫ ξ, (halfSpaceExponent ξ).smulRight
      (Complex.exp (halfSpaceExponent ξ q) • G ξ)) q := by
  rw [show halfSpaceExt G = fun p => ∫ ξ, Complex.exp (halfSpaceExponent ξ p) • G ξ from
    funext (halfSpaceExt_eq_integral G)]
  have hs : {p : EuclideanSpace ℝ (Fin n) × ℝ | q.2 / 2 < p.2} ∈ 𝓝 q :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds (by change q.2 / 2 < q.2; linarith)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun ξ => 4 * π * ((1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * (q.2 / 2))) * ‖G ξ‖)) hs
    (Eventually.of_forall fun p => aestronglyMeasurable_cexp_smul hG p) ?_
    (aestronglyMeasurable_smulRight_cexp_smul hG q)
    (Eventually.of_forall fun ξ p hp => norm_smulRight_cexp_smul_le ξ (le_of_lt hp) (G ξ))
    ((hG.2 _ (half_pos hq)).const_mul _)
    (Eventually.of_forall fun ξ p _ => hasFDerivAt_cexp_halfSpaceExponent_smul ξ p (G ξ))
  refine (hG.integrable_exp_smul hq).norm.mono' (aestronglyMeasurable_cexp_smul hG q)
    (Eventually.of_forall fun ξ => le_of_eq ?_)
  rw [norm_smul, norm_smul, norm_cexp_halfSpaceExponent,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **`U` is `C¹` on the open upper half space.** -/
theorem contDiffOn_halfSpaceExt (hG : HalfSpaceSymbol G) :
    ContDiffOn ℝ 1 (halfSpaceExt G) {q | 0 < q.2} := by
  have hS : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const continuous_snd
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hS,
    contDiffOn_zero]
  refine ⟨fun q hq => (hasFDerivAt_halfSpaceExt hG hq).differentiableAt.differentiableWithinAt,
    by simp, fun q hq => ?_⟩
  have hq : (0 : ℝ) < q.2 := hq
  have heq : (fun p => ∫ ξ, (halfSpaceExponent ξ).smulRight
      (Complex.exp (halfSpaceExponent ξ p) • G ξ)) =ᶠ[𝓝 q] fderiv ℝ (halfSpaceExt G) := by
    filter_upwards [hS.mem_nhds hq] with p hp
    exact (hasFDerivAt_halfSpaceExt hG hp).fderiv.symm
  have hs : {p : EuclideanSpace ℝ (Fin n) × ℝ | q.2 / 2 < p.2} ∈ 𝓝 q :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds (by change q.2 / 2 < q.2; linarith)
  refine (ContinuousAt.congr ?_ heq).continuousWithinAt
  refine continuousAt_of_dominated
    (bound := fun ξ => 4 * π * ((1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * (q.2 / 2))) * ‖G ξ‖))
    (Eventually.of_forall fun p => aestronglyMeasurable_smulRight_cexp_smul hG p) ?_
    ((hG.2 _ (half_pos hq)).const_mul _)
    (Eventually.of_forall fun ξ => ?_)
  · filter_upwards [hs] with p hp
    exact Eventually.of_forall fun ξ => norm_smulRight_cexp_smul_le ξ (le_of_lt hp) (G ξ)
  · exact (continuous_smulRight_complex.comp (continuous_const.prodMk
      ((Complex.continuous_exp.comp (halfSpaceExponent ξ).continuous).smul
        continuous_const))).continuousAt

/-- **The derivative of `U`**: at `(x, z)` with `z > 0`, in the direction `(v, t)`,
`DU(x, z)(v, t) = 𝓕⁻((2πi⟨ξ, v⟩ − 2π|ξ|t) e^{−2π|ξ|z} G)(x)`. -/
theorem fderiv_halfSpaceExt (hG : HalfSpaceSymbol G) {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : 0 < q.2)
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fderiv ℝ (halfSpaceExt G) q (v, t) =
      𝓕⁻ (fun ξ => ((2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ) - (2 * Real.pi * ‖ξ‖ * t : ℝ)) *
        (Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℂ)) • G ξ) q.1 := by
  have hint : Integrable (fun ξ => (halfSpaceExponent ξ).smulRight
      (Complex.exp (halfSpaceExponent ξ q) • G ξ)) :=
    ((hG.2 _ hq).const_mul (4 * π)).mono'
      (aestronglyMeasurable_smulRight_cexp_smul hG q)
      (Eventually.of_forall fun ξ => norm_smulRight_cexp_smul_le ξ le_rfl (G ξ))
  rw [(hasFDerivAt_halfSpaceExt hG hq).fderiv, ContinuousLinearMap.integral_apply hint,
    Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [cexp_halfSpaceExponent, halfSpaceExponent_apply, Circle.smul_def, smul_smul, smul_smul]
  congr 1
  ring

end ClassicalAnalysis
