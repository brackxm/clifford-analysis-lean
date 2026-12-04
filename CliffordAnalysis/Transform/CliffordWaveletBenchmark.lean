/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordMorletWavelet
public import ClassicalAnalysis.Fourier.MorletProfile

/-!
# Benchmarking three-dimensional Clifford wavelets

[BS02b, §§3–4] tests the Clifford–Hermite wavelet `ψ₁(x) = e^{−|x|²/2} x` and the Clifford–Morlet
wavelet `Ψ₁(x) = e^{i⟨ξ₀, x⟩} e^{−|x|²/2} x` in `ℝ³` on scalar benchmark signals: the infinite rod
`δ(y)δ(z)`, the thin plate `δ(z)`, the semi-infinite rod along the positive `x`-axis and the rod on
`[−1, 1]`.  These signals are measures, and the continuous wavelet transform
`F(a, b, s) = ⟨ψ^{a,b,s}, f⟩ = ∫ (ψ^{a,b,s}(x))† f(x) dx` of [BS01] extends to a real measure `μ` as
`∫ (ψ^{a,b,s}(x))† dμ(x)` (`cliffordSpinWaveletMeasureTransform`), the transform of a density `f` being
that of `f dx` (`cliffordSpinWaveletMeasureTransform_withDensity`).  [BS02b] displays the transforms
without the conjugation, `∫ ψ^{a,b,s}(x) dμ(x)` (`cliffordSpinWaveletMeasurePairing`), whose conjugate
the transform is (`cliffordSpinWaveletMeasureTransform_eq_dagger`).

## Main results

* `cliffordSpinWaveletMeasureTransform_withDensity`, `cliffordSpinWaveletMeasureTransform_eq_dagger`;
* `lineSignal`, `planeSignal` and the four benchmark signals `rodSignal`, `thinPlateSignal`,
  `halfRodSignal`, `segmentSignal`;
* `cliffordDagger_cliffordSpinWaveletFamily_hermite_one` — `(ψ₁^{a,b,s}(x))† =
  −a^{−3/2} e^{−|x−b|²/(2a²)} (x − b)/a` is the filter function `D_1^σ(b − x)` of [BDeSS03, §9] with
  `σ = √2 a` and `γ_1 = −a^{−3/2}`, so that the transforms of the four signals with `ψ₁` are the
  coefficients of `ClassicalAnalysis/HermiteTransform/HermiteTransformBenchmark.lean`
  (`hermiteTransform_rodSignal`, `_thinPlateSignal`, `_halfRodSignal`, `_segmentSignal`), here in the
  closed forms of [BS02b, §3] (`hermiteTransform_rodSignal_eq`, …), with their zeros, decay and limits
  (`tendsto_pow_smul_hermiteTransform_rodSignal`, …) and the peak `a^{−1/2}` at the origin
  (`hermiteTransform_halfRodSignal_peak`);
* `morletPairing_lineSignal` — along the `x`-axis, the displayed transform of a line signal with
  `Ψ₁` is `a^{−3/2} ∫ e^{iλ(t−b₁)/a} ((t − b₁)/a) e^{−(t−b₁)²/(2a²)} dν(t) e₁`, `λ` the `e₁`-component of
  the rotated wave vector `ξ₁ = s ξ₀ s̄`; for the infinite rod `a^{−1/2} ĝ(−λ) e₁`
  (`morletPairing_rodSignal`), for the semi-infinite rod `a^{−1/2} ∫_{−b₁/a}^∞ … e₁`
  (`morletPairing_halfRodSignal`) with its limits as `b₁ → ∓∞`, for the segment
  `a^{−1/2} ∫_{(−1−b₁)/a}^{(1−b₁)/a} … e₁` (`morletPairing_segmentSignal`), and their values at `λ = 0`;
* the printed forms of [BS02b] refuted: the displays without the conjugation
  (`not_hermiteTransform_rodSignal_eq_pairing`, `not_morletTransform_halfRodSignal_eq_pairing`), `√(2π)` for
  `2π` (`not_hermiteTransform_thinPlateSignal_printed`), the infinite rod without `e₁`
  (`not_morletPairing_rodSignal_printed`), the limit `√(π/(2a))` (`not_tendsto_morletPairing_halfRodSignal_printed`)
  and the lower limit `−(−1 − b₁)/a` (`not_morletPairing_segmentSignal_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped RealInnerProductSpace NNReal

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The transform of a measure signal -/

section General

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **The continuous wavelet transform of a real measure signal** `μ`:
`F(a, b, s) = ∫ (ψ^{a,b,s}(x))† dμ(x)`. -/
def cliffordSpinWaveletMeasureTransform (ψ : E → V) (μ : Measure E) (a : ℝ) (b : E) (s : Spin) : V :=
  ∫ x, cliffordDagger m (cliffordSpinWaveletFamily ψ a b s x) ∂μ

/-- The integral `∫ ψ^{a,b,s}(x) dμ(x)` of the family against a measure signal, the transform
without the conjugation. -/
def cliffordSpinWaveletMeasurePairing (ψ : E → V) (μ : Measure E) (a : ℝ) (b : E) (s : Spin) : V :=
  ∫ x, cliffordSpinWaveletFamily ψ a b s x ∂μ

/-- The transform is the conjugate of the pairing. -/
theorem cliffordSpinWaveletMeasureTransform_eq_dagger (ψ : E → V) (μ : Measure E) (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinWaveletMeasureTransform ψ μ a b s = cliffordDagger m (cliffordSpinWaveletMeasurePairing ψ μ a b s) :=
  (cliffordDaggerCLE m).integral_comp_comm _

/-- **The transform of a density**: for `μ = f dx`, `f ≥ 0` measurable, the transform of the measure is
the transform `⟨ψ^{a,b,s}, f⟩` of the function. -/
theorem cliffordSpinWaveletMeasureTransform_withDensity (ψ : E → V) {f : E → ℝ≥0} (hf : Measurable f) (a : ℝ)
    (b : E) (s : Spin) :
    cliffordSpinWaveletMeasureTransform ψ (volume.withDensity fun x => f x) a b s =
      cliffordSpinWaveletTransform ψ (fun x => ((f x : ℝ) : ℂ) • cliffordC m 1) a b s := by
  rw [cliffordSpinWaveletMeasureTransform, integral_withDensity_eq_integral_smul hf,
    cliffordSpinWaveletTransform_eq]
  congr 1; funext x
  rw [cliffordPairingC_apply, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_right, NNReal.smul_def,
    Complex.coe_smul]

theorem continuous_cliffordSpinWaveletFamily {ψ : E → V} (hψ : Continuous ψ) (a : ℝ) (b : E) (s : Spin) :
    Continuous (cliffordSpinWaveletFamily ψ a b s) := by
  rw [show cliffordSpinWaveletFamily ψ a b s = fun x => (a ^ (-(m : ℝ) / 2)) •
      cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) from
    funext (cliffordSpinWaveletFamily_apply ψ a b s)]
  exact ((cliffordSpinConj s).continuous.comp (hψ.comp (((spinSandwich s).symm.continuous.comp
    (continuous_id.sub continuous_const)).const_smul a⁻¹))).const_smul (a ^ (-(m : ℝ) / 2))

/-- The signal carried by the line `ℝv`, with the weight `ν` on the parameter `t` of `tv`. -/
def lineSignal (ν : Measure ℝ) (v : E) : Measure E := ν.map fun t => t • v

/-- The signal carried by the plane spanned by `v` and `w`, with the area measure of the parameters. -/
def planeSignal (v w : E) : Measure E := (volume : Measure (ℝ × ℝ)).map fun st => st.1 • v + st.2 • w

theorem cliffordSpinWaveletMeasureTransform_lineSignal {ψ : E → V} (hψ : Continuous ψ) (ν : Measure ℝ) (v : E)
    (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinWaveletMeasureTransform ψ (lineSignal ν v) a b s =
      ∫ t, cliffordDagger m (cliffordSpinWaveletFamily ψ a b s (t • v)) ∂ν :=
  integral_map (by fun_prop)
    ((cliffordDagger m).continuous.comp (continuous_cliffordSpinWaveletFamily hψ a b s)).aestronglyMeasurable

theorem cliffordSpinWaveletMeasurePairing_lineSignal {ψ : E → V} (hψ : Continuous ψ) (ν : Measure ℝ) (v : E)
    (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinWaveletMeasurePairing ψ (lineSignal ν v) a b s =
      ∫ t, cliffordSpinWaveletFamily ψ a b s (t • v) ∂ν :=
  integral_map (by fun_prop) (continuous_cliffordSpinWaveletFamily hψ a b s).aestronglyMeasurable

theorem cliffordSpinWaveletMeasureTransform_planeSignal {ψ : E → V} (hψ : Continuous ψ) (v w : E)
    (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinWaveletMeasureTransform ψ (planeSignal v w) a b s =
      ∫ st : ℝ × ℝ, cliffordDagger m (cliffordSpinWaveletFamily ψ a b s (st.1 • v + st.2 • w)) :=
  integral_map (by fun_prop)
    ((cliffordDagger m).continuous.comp (continuous_cliffordSpinWaveletFamily hψ a b s)).aestronglyMeasurable

end General

/-! ## The benchmark signals in `ℝ³` -/

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝐞₁" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₂" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₃" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "Spin₃" => spinGroup (euclideanQuadraticForm 3)

/-- **The infinite rod** `f^{(1)} = δ(y)δ(z)` along the `x`-axis. -/
def rodSignal : Measure ℝ³ := lineSignal volume 𝐞₁

/-- **The thin plate** `f^{(2)} = δ(z)` in the `(x, y)`-plane. -/
def thinPlateSignal : Measure ℝ³ := planeSignal 𝐞₁ 𝐞₂

/-- **The semi-infinite rod** along the positive `x`-axis. -/
def halfRodSignal : Measure ℝ³ := lineSignal (volume.restrict (Ioi 0)) 𝐞₁

/-- **The rod of finite length** on `[−1, 1]` of the `x`-axis. -/
def segmentSignal : Measure ℝ³ := lineSignal (volume.restrict (Icc (-1) 1)) 𝐞₁

/-! ## The Clifford–Hermite wavelet `ψ₁` -/

section Hermite

variable {a : ℝ}

/-- `a^{3/2} = a √a`. -/
theorem rpow_three_halves (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- The constant `γ_1 = −a^{−3/2}` of the filter function matching `ψ₁` at the scale `a`. -/
abbrev benchmarkScaleConst (a : ℝ) : ℝ := -(a ^ ((3 : ℝ) / 2))⁻¹

/-- `4/(σ³γ_1) σ⁻¹ = −a^{−5/2}` for `σ = √2 a`, `γ_1 = −a^{−3/2}`. -/
theorem benchmarkScaleConst_mul (ha : 0 < a) :
    4 / ((√2 * a) ^ 3 * benchmarkScaleConst a) * (√2 * a)⁻¹ = -((a ^ ((3 : ℝ) / 2))⁻¹ * a⁻¹) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  have h20 : 0 < √2 := by positivity
  have hσ4 : √2 * a * (√2 * a) ^ 3 = 4 * a ^ 4 := by
    rw [← pow_succ', show (√2 * a) ^ 4 = ((√2 * a) ^ 2) ^ 2 by ring, mul_pow, h2]; ring
  rw [benchmarkScaleConst, rpow_three_halves ha.le, mul_comm, ← div_eq_inv_mul, div_div,
    mul_comm ((√2 * a) ^ 3) _, mul_assoc, mul_comm _ (√2 * a), hσ4]
  field_simp
  rw [hs]

/-- **`(ψ₁^{a,b,s}(x))† = D_1^σ(b − x)`**, `σ = √2 a`, `γ_1 = −a^{−3/2}`:
`(ψ₁^{a,b,s}(x))† = −a^{−3/2} e^{−|x−b|²/(2a²)} (x − b)/a`. -/
theorem cliffordDagger_cliffordSpinWaveletFamily_hermite_one (ha : 0 < a) (b x : ℝ³) (s : Spin₃) :
    cliffordDagger 3 (cliffordSpinWaveletFamily (cliffordHermiteWaveletC 3 1) a b s x) =
      cliffordVecCL 3 (benchmarkFilter (√2 * a) (benchmarkScaleConst a) (b - x)) := by
  rw [cliffordSpinWaveletFamily_cliffordHermiteWaveletC, cliffordWaveletFamily, cliffordHermiteWaveletC_one,
    (cliffordDagger 3).map_smul, (cliffordDagger 3).map_smul, cliffordDagger_cliffordVecCL, ← map_neg,
    ← map_smul, ← map_smul]
  congr 1
  have hP : a ^ ((3 : ℝ) / 2) = a * √a := rpow_three_halves ha.le
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm : a ^ (-((3 : ℕ) : ℝ) / 2) = (a * √a)⁻¹ := by
    rw [show -((3 : ℕ) : ℝ) / 2 = -((3 : ℝ) / 2) by push_cast; ring, Real.rpow_neg ha.le, hP]
  have hn : -‖b - x‖ ^ 2 / (√2 * a) ^ 2 = -‖a⁻¹ • (x - b)‖ ^ 2 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha, norm_sub_rev, mul_pow, mul_pow, h2]
    field_simp
  rw [benchmarkFilter, hm, benchmarkScaleConst, hP, hn]
  ext i
  simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
  have hC := benchmarkScaleConst_mul ha
  rw [benchmarkScaleConst, hP] at hC
  linear_combination (-(rexp (-‖a⁻¹ • (x - b)‖ ^ 2 / 2) * (x i - b i))) * hC

/-- The transform of the infinite rod with `ψ₁` is the coefficient `L_1^σ` of [BDeSS03, §9]. -/
theorem hermiteTransform_rodSignal (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s =
      cliffordVecCL 3 (infiniteRodCoefficient (√2 * a) (benchmarkScaleConst a) b) := by
  rw [rodSignal, cliffordSpinWaveletMeasureTransform_lineSignal (cliffordHermiteWaveletC 3 1).continuous]
  simp_rw [cliffordDagger_cliffordSpinWaveletFamily_hermite_one ha]
  exact (cliffordVecCL 3).integral_comp_comm (integrable_benchmarkFilter_line (by positivity) _ b)

/-- The transform of the thin plate with `ψ₁` is the coefficient `F_1^σ` of [BDeSS03, §9]. -/
theorem hermiteTransform_thinPlateSignal (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) thinPlateSignal a b s =
      cliffordVecCL 3 (thinPlateCoefficient (√2 * a) (benchmarkScaleConst a) b) := by
  rw [thinPlateSignal, cliffordSpinWaveletMeasureTransform_planeSignal (cliffordHermiteWaveletC 3 1).continuous]
  simp_rw [cliffordDagger_cliffordSpinWaveletFamily_hermite_one ha]
  exact (cliffordVecCL 3).integral_comp_comm (integrable_benchmarkFilter_plane (by positivity) _ b)

/-- The transform of the semi-infinite rod with `ψ₁` is the coefficient `R_1^σ` of [BDeSS03, §9]. -/
theorem hermiteTransform_halfRodSignal (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a b s =
      cliffordVecCL 3 (semiInfiniteRodCoefficient (√2 * a) (benchmarkScaleConst a) b) := by
  rw [halfRodSignal, cliffordSpinWaveletMeasureTransform_lineSignal (cliffordHermiteWaveletC 3 1).continuous]
  simp_rw [cliffordDagger_cliffordSpinWaveletFamily_hermite_one ha]
  exact (cliffordVecCL 3).integral_comp_comm (integrable_benchmarkFilter_line (by positivity) _ b).integrableOn

/-- The transform of the rod on `[−1, 1]` with `ψ₁` is the coefficient `T_1^σ` of [BDeSS03, §9]. -/
theorem hermiteTransform_segmentSignal (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) segmentSignal a b s =
      cliffordVecCL 3 (finiteRodCoefficient (√2 * a) (benchmarkScaleConst a) b) := by
  rw [segmentSignal, cliffordSpinWaveletMeasureTransform_lineSignal (cliffordHermiteWaveletC 3 1).continuous]
  simp_rw [cliffordDagger_cliffordSpinWaveletFamily_hermite_one ha]
  exact (cliffordVecCL 3).integral_comp_comm (integrable_benchmarkFilter_line (by positivity) _ b).integrableOn

/-! ### The closed forms of [BS02b, §3] -/

theorem sqrt_two_mul_sq (a : ℝ) : (√2 * a) ^ 2 = 2 * a ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

theorem sqrt_two_mul_sq_mul_benchmarkScaleConst (ha : 0 < a) :
    (√2 * a) ^ 2 * benchmarkScaleConst a = -(2 * √a) := by
  have hs : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  rw [sqrt_two_mul_sq, benchmarkScaleConst, rpow_three_halves ha.le]
  field_simp
  rw [hs]

theorem sqrt_two_mul_cube_mul_benchmarkScaleConst (ha : 0 < a) :
    (√2 * a) ^ 3 * benchmarkScaleConst a = -(2 * √2 * a ^ ((3 : ℝ) / 2)) := by
  have hs : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [benchmarkScaleConst, rpow_three_halves ha.le, mul_pow, show √2 ^ 3 = √2 ^ 2 * √2 by ring, h2]
  field_simp
  rw [hs]

/-- **[BS02b, §3]**: the infinite rod,
`F_1^{(1)}(a, b) = √(2π)/a^{3/2} e^{−b_2²/(2a²)} e^{−b_3²/(2a²)} (b_2e_2 + b_3e_3)`. -/
theorem hermiteTransform_rodSignal_eq (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s =
      cliffordVecCL 3 ((√(2 * π) / a ^ ((3 : ℝ) / 2) * rexp (-b 1 ^ 2 / (2 * a ^ 2)) *
        rexp (-b 2 ^ 2 / (2 * a ^ 2))) • (b 1 • 𝐞₂ + b 2 • 𝐞₃)) := by
  have hP : 0 < a ^ ((3 : ℝ) / 2) := by positivity
  rw [hermiteTransform_rodSignal ha, infiniteRodCoefficient_eq (by positivity),
    sqrt_two_mul_cube_mul_benchmarkScaleConst ha, sqrt_two_mul_sq, Real.sqrt_mul (by norm_num)]
  congr 4
  field_simp
  linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **[BS02b, §3]**: the thin plate, `F_1^{(2)}(a, b) = 2π/a^{1/2} e^{−b_3²/(2a²)} b_3 e_3`. -/
theorem hermiteTransform_thinPlateSignal_eq (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) thinPlateSignal a b s =
      cliffordVecCL 3 ((2 * π / √a * rexp (-b 2 ^ 2 / (2 * a ^ 2)) * b 2) • 𝐞₃) := by
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  rw [hermiteTransform_thinPlateSignal ha, thinPlateCoefficient_eq (by positivity),
    sqrt_two_mul_sq_mul_benchmarkScaleConst ha, sqrt_two_mul_sq]
  congr 4
  field_simp
  norm_num

/-- **[BS02b, §3]**: the semi-infinite rod, `F_1^{(3)}(a, b) = e_1(−a^{−1/2} e^{−|b|²/(2a²)}) +
√π/(a^{3/2}√2) (1 + erf(b_1/(a√2))) e^{−b_2²/(2a²)} e^{−b_3²/(2a²)} (b_2e_2 + b_3e_3)`. -/
theorem hermiteTransform_halfRodSignal_eq (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a b s =
      cliffordVecCL 3 ((-(√a)⁻¹ * rexp (-‖b‖ ^ 2 / (2 * a ^ 2))) • 𝐞₁ +
        (√π / (a ^ ((3 : ℝ) / 2) * √2) * (1 + erf (b 0 / (a * √2))) * rexp (-b 1 ^ 2 / (2 * a ^ 2)) *
          rexp (-b 2 ^ 2 / (2 * a ^ 2))) • (b 1 • 𝐞₂ + b 2 • 𝐞₃)) := by
  have hP : 0 < a ^ ((3 : ℝ) / 2) := by positivity
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  rw [hermiteTransform_halfRodSignal ha, semiInfiniteRodCoefficient_eq (by positivity),
    sqrt_two_mul_sq_mul_benchmarkScaleConst ha, sqrt_two_mul_cube_mul_benchmarkScaleConst ha, sqrt_two_mul_sq,
    mul_comm √2 a, sub_eq_add_neg, ← neg_smul]
  congr 4
  · field_simp
  · field_simp

/-- **[BS02b, §3]**: on the `x`-axis, `F_1^{(3)}(a, b_1e_1) = e_1(−a^{−1/2} e^{−b_1²/(2a²)})`. -/
theorem hermiteTransform_halfRodSignal_axis (ha : 0 < a) (t : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a (t • 𝐞₁) s =
      cliffordVecCL 3 ((-(√a)⁻¹ * rexp (-t ^ 2 / (2 * a ^ 2))) • 𝐞₁) := by
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  rw [hermiteTransform_halfRodSignal ha, semiInfiniteRodCoefficient_axis (by positivity),
    sqrt_two_mul_sq_mul_benchmarkScaleConst ha, sqrt_two_mul_sq]
  congr 3
  field_simp

/-- `|e₁| = 1` in `ℂ₃`. -/
theorem norm_cliffordVecCL_single_zero : ‖cliffordVecCL 3 𝐞₁‖ = 1 := by
  rw [norm_cliffordVecCL]; simp

/-- **[BS02b, §3]**: the peak at the origin: on the `x`-axis `|F_1^{(3)}(a, b_1e_1)|` is largest at
`b_1 = 0`, where it is `a^{−1/2}`. -/
theorem hermiteTransform_halfRodSignal_peak (ha : 0 < a) (s : Spin₃) :
    IsMaxOn (fun t : ℝ => ‖cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a
        (t • 𝐞₁) s‖) univ 0 ∧
      ‖cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a ((0 : ℝ) • 𝐞₁) s‖ =
        (√a)⁻¹ := by
  have hn : ∀ t : ℝ, ‖cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a
      (t • 𝐞₁) s‖ = (√a)⁻¹ * rexp (-t ^ 2 / (2 * a ^ 2)) := fun t => by
    rw [hermiteTransform_halfRodSignal_axis ha, map_smul, norm_smul, norm_cliffordVecCL_single_zero, mul_one,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 ha)), abs_of_pos (Real.exp_pos _)]
  refine ⟨isMaxOn_iff.2 fun t _ => ?_, ?_⟩
  · rw [hn, hn]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_pos.2 (Real.sqrt_pos.2 ha)).le
    have : 0 ≤ t ^ 2 / (2 * a ^ 2) := by positivity
    rw [show -(0 : ℝ) ^ 2 / (2 * a ^ 2) = 0 by ring, neg_div]
    linarith
  · rw [hn]; simp

/-- The height `a^{−1/2}` of the peak grows as the scale `a` decreases. -/
theorem strictAntiOn_inv_sqrt : StrictAntiOn (fun a : ℝ => (√a)⁻¹) (Ioi 0) := fun _ ha _ _ hab =>
  inv_strictAnti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_lt_sqrt (le_of_lt ha) hab)

/-- **[BS02b, §3]**: the rod on `[−1, 1]`, `F_1^{(4)}(a, b) = −e_1 a^{−1/2} e^{−(b_2²+b_3²)/(2a²)}
(e^{−(1+b_1)²/(2a²)} − e^{−(1−b_1)²/(2a²)}) + (b_2e_2 + b_3e_3) √π/(a^{3/2}√2)
(erf((1+b_1)/(a√2)) − erf((−1+b_1)/(a√2))) e^{−b_2²/(2a²)} e^{−b_3²/(2a²)}`. -/
theorem hermiteTransform_segmentSignal_eq (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) segmentSignal a b s =
      cliffordVecCL 3 (-(((√a)⁻¹ * rexp (-(b 1 ^ 2 + b 2 ^ 2) / (2 * a ^ 2)) *
          (rexp (-(1 + b 0) ^ 2 / (2 * a ^ 2)) - rexp (-(1 - b 0) ^ 2 / (2 * a ^ 2)))) • 𝐞₁) +
        (√π / (a ^ ((3 : ℝ) / 2) * √2) * (erf ((1 + b 0) / (a * √2)) - erf ((-1 + b 0) / (a * √2))) *
          rexp (-b 1 ^ 2 / (2 * a ^ 2)) * rexp (-b 2 ^ 2 / (2 * a ^ 2))) • (b 1 • 𝐞₂ + b 2 • 𝐞₃)) := by
  have hP : 0 < a ^ ((3 : ℝ) / 2) := by positivity
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  rw [hermiteTransform_segmentSignal ha, finiteRodCoefficient_eq (by positivity),
    sqrt_two_mul_sq_mul_benchmarkScaleConst ha, sqrt_two_mul_cube_mul_benchmarkScaleConst ha, sqrt_two_mul_sq,
    mul_comm √2 a, sub_eq_add_neg, ← neg_smul, ← neg_smul]
  congr 4
  · field_simp
  · field_simp

/-- **[BS02b, §3]**: on the `x`-axis,
`F_1^{(4)}(a, b_1e_1) = −e_1 a^{−1/2} (e^{−(1+b_1)²/(2a²)} − e^{−(1−b_1)²/(2a²)})`, the profile of
`ClassicalAnalysis/HermiteTransform/HermiteTransformBenchmark.lean` at `σ = √2 a`. -/
theorem hermiteTransform_segmentSignal_axis (ha : 0 < a) (t : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) segmentSignal a (t • 𝐞₁) s =
        cliffordVecCL 3 (-(((√a)⁻¹ * (rexp (-(1 + t) ^ 2 / (2 * a ^ 2)) - rexp (-(1 - t) ^ 2 / (2 * a ^ 2)))) •
          𝐞₁)) ∧
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) segmentSignal a (t • 𝐞₁) s =
        cliffordVecCL 3 ((-(√a)⁻¹ * finiteRodProfile (√2 * a) t) • 𝐞₁) := by
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  have h : cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) segmentSignal a (t • 𝐞₁) s =
      cliffordVecCL 3 ((-(√a)⁻¹ * finiteRodProfile (√2 * a) t) • 𝐞₁) := by
    rw [hermiteTransform_segmentSignal ha, finiteRodCoefficient_axis (by positivity),
      sqrt_two_mul_sq_mul_benchmarkScaleConst ha, finiteRodProfile]
    congr 3
    field_simp
  refine ⟨?_, h⟩
  rw [h, finiteRodProfile, sqrt_two_mul_sq, ← neg_smul, neg_mul]

/-! ### The properties read off the closed forms -/

/-- The transform with `ψ₁` does not depend on `s ∈ Spin(m)`. -/
theorem cliffordSpinWaveletMeasureTransform_hermite_spin {m : ℕ} (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) (a : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC m n) μ a b s =
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC m n) μ a b 1 := by
  simp only [cliffordSpinWaveletMeasureTransform, cliffordSpinWaveletFamily_cliffordHermiteWaveletC]

/-- The infinite rod: the transform vanishes on the `x`-axis. -/
theorem hermiteTransform_rodSignal_eq_zero (ha : 0 < a) {b : ℝ³} (h₂ : b 1 = 0) (h₃ : b 2 = 0) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s = 0 := by
  rw [hermiteTransform_rodSignal ha, infiniteRodCoefficient_eq_zero (by positivity) _ h₂ h₃, map_zero]

/-- The infinite rod: the transform decays rapidly as `(b_2, b_3) → ∞`, faster than any power,
uniformly in `b_1`. -/
theorem tendsto_pow_smul_hermiteTransform_rodSignal (ha : 0 < a) (s : Spin₃) (k : ℕ) :
    Tendsto (fun b : ℝ³ => (b 1 ^ 2 + b 2 ^ 2) ^ k •
        cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s)
      (comap (fun b : ℝ³ => b 1 ^ 2 + b 2 ^ 2) atTop) (𝓝 0) := by
  have h := ((cliffordVecCL 3).continuous.tendsto 0).comp
    (tendsto_pow_smul_infiniteRodCoefficient (show 0 < √2 * a by positivity) (benchmarkScaleConst a) k)
  rw [map_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp_apply, map_smul, hermiteTransform_rodSignal ha]

/-- The thin plate: the transform vanishes in the `(x, y)`-plane. -/
theorem hermiteTransform_thinPlateSignal_eq_zero (ha : 0 < a) {b : ℝ³} (h : b 2 = 0) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) thinPlateSignal a b s = 0 := by
  rw [hermiteTransform_thinPlateSignal ha, thinPlateCoefficient_eq_zero (by positivity) _ h, map_zero]

/-- The thin plate: the transform vanishes as `|b_3| → ∞`. -/
theorem tendsto_hermiteTransform_thinPlateSignal (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) thinPlateSignal a b s)
      (comap (fun b : ℝ³ => |b 2|) atTop) (𝓝 0) := by
  have h := ((cliffordVecCL 3).continuous.tendsto 0).comp
    (tendsto_thinPlateCoefficient (show 0 < √2 * a by positivity) (benchmarkScaleConst a))
  rw [map_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp_apply, hermiteTransform_thinPlateSignal ha]

/-- The semi-infinite rod: the transform vanishes as `b_1 → −∞`, uniformly in `(b_2, b_3)`. -/
theorem tendsto_hermiteTransform_halfRodSignal_atBot (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a b s)
      (comap (fun b : ℝ³ => b 0) atBot) (𝓝 0) := by
  have h := ((cliffordVecCL 3).continuous.tendsto 0).comp
    (tendsto_semiInfiniteRodCoefficient_atBot (show 0 < √2 * a by positivity) (benchmarkScaleConst a))
  rw [map_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp_apply, hermiteTransform_halfRodSignal ha]

/-- The semi-infinite rod: as `b_1 → +∞` the transform becomes perpendicular to the `x`-axis, the
transform of the infinite rod, uniformly in `(b_2, b_3)`. -/
theorem tendsto_hermiteTransform_halfRodSignal_sub_atTop (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) halfRodSignal a b s -
        cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s)
      (comap (fun b : ℝ³ => b 0) atTop) (𝓝 0) := by
  have h := ((cliffordVecCL 3).continuous.tendsto 0).comp
    (tendsto_semiInfiniteRodCoefficient_sub_atTop (show 0 < √2 * a by positivity) (benchmarkScaleConst a))
  rw [map_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp_apply, map_sub, hermiteTransform_halfRodSignal ha, hermiteTransform_rodSignal ha]

/-- The infinite rod: the transform is perpendicular to the `x`-axis, a vector with no `e_1`-component. -/
theorem hermiteTransform_rodSignal_perp (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    ∃ v : ℝ³, v 0 = 0 ∧
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s = cliffordVecCL 3 v :=
  ⟨_, infiniteRodCoefficient_apply_zero (by positivity) _ b, hermiteTransform_rodSignal ha b s⟩

/-- The rod on `[−1, 1]`: the transform vanishes as `b_1 → +∞`, uniformly in `(b_2, b_3)`. -/
theorem tendsto_hermiteTransform_segmentSignal_atTop (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) segmentSignal a b s)
      (comap (fun b : ℝ³ => b 0) atTop) (𝓝 0) := by
  have h := ((cliffordVecCL 3).continuous.tendsto 0).comp
    (tendsto_finiteRodCoefficient_atTop (show 0 < √2 * a by positivity) (benchmarkScaleConst a))
  rw [map_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp_apply, hermiteTransform_segmentSignal ha]

/-- The rod on `[−1, 1]`: the transform vanishes as `b_1 → −∞`, uniformly in `(b_2, b_3)`. -/
theorem tendsto_hermiteTransform_segmentSignal_atBot (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) segmentSignal a b s)
      (comap (fun b : ℝ³ => b 0) atBot) (𝓝 0) := by
  have h := ((cliffordVecCL 3).continuous.tendsto 0).comp
    (tendsto_finiteRodCoefficient_atBot (show 0 < √2 * a by positivity) (benchmarkScaleConst a))
  rw [map_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp_apply, hermiteTransform_segmentSignal ha]

/-! ### Printed forms refuted -/

/-- The thin plate with the printed constant `√(2π)` for `2π`: false at `a = 1`, `b = e_3`. -/
theorem not_hermiteTransform_thinPlateSignal_printed :
    ¬ ∀ a : ℝ, 0 < a → ∀ (b : ℝ³) (s : Spin₃),
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) thinPlateSignal a b s =
        cliffordVecCL 3 ((√(2 * π) / √a * rexp (-b 2 ^ 2 / (2 * a ^ 2)) * b 2) • 𝐞₃) := by
  intro h
  have h1 := h 1 one_pos 𝐞₃ 1
  rw [hermiteTransform_thinPlateSignal_eq one_pos] at h1
  have h3 := congrArg (fun v => ‖v‖) h1
  simp only [norm_cliffordVecCL, norm_smul, Real.sqrt_one, div_one] at h3
  have he : ‖𝐞₃‖ = 1 := by simp
  have hb : (𝐞₃ : ℝ³) 2 = 1 := by simp
  rw [he, hb] at h3
  have hπ : 0 < 2 * π := by positivity
  have hlt : √(2 * π) < 2 * π := by
    rw [Real.sqrt_lt' hπ]; nlinarith [Real.pi_gt_three]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hπ, abs_of_pos (Real.sqrt_pos.2 hπ), abs_of_pos (Real.exp_pos _),
    mul_one] at h3
  have := Real.exp_pos (-1 ^ 2 / (2 * 1 ^ 2))
  nlinarith

/-- The displayed transform `∫ ψ₁^{a,b,s} f` without the conjugation, applied to the infinite rod, is
the negative of the transform, and differs from it at `a = 1`, `b = e_2`. -/
theorem not_hermiteTransform_rodSignal_eq_pairing :
    ¬ ∀ a : ℝ, 0 < a → ∀ (b : ℝ³) (s : Spin₃),
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s =
        cliffordSpinWaveletMeasurePairing (cliffordHermiteWaveletC 3 1) rodSignal a b s := by
  intro h
  have h1 := h 1 one_pos 𝐞₂ 1
  have hd := cliffordSpinWaveletMeasureTransform_eq_dagger (cliffordHermiteWaveletC 3 1) rodSignal 1 𝐞₂ 1
  rw [← h1, hermiteTransform_rodSignal_eq one_pos, cliffordDagger_cliffordVecCL, eq_neg_iff_add_eq_zero,
    ← two_smul ℝ] at hd
  have h3 := congrArg norm hd
  rw [norm_smul, norm_cliffordVecCL, norm_smul, norm_zero] at h3
  have hv : ‖(𝐞₂ : ℝ³) 1 • 𝐞₂ + (𝐞₂ : ℝ³) 2 • 𝐞₃‖ = 1 := by simp
  rw [hv] at h3
  have hc : 0 < √(2 * π) / 1 ^ ((3 : ℝ) / 2) * rexp (-(𝐞₂ : ℝ³) 1 ^ 2 / (2 * 1 ^ 2)) *
      rexp (-(𝐞₂ : ℝ³) 2 ^ 2 / (2 * 1 ^ 2)) := by
    have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc] at h3
  norm_num at h3
  exact (Real.sqrt_pos.2 Real.pi_pos).ne' h3

end Hermite

/-! ## The Clifford–Morlet wavelet `Ψ₁` along the `x`-axis -/

section Morlet

variable {a : ℝ}

/-- **The displayed transform of a line signal along the `x`-axis** with `Ψ₁`, `b = b₁e₁`:
`∫ Ψ₁^{a,b,s}(te₁) dν(t) = a^{−3/2} ∫ e^{iλ(t−b₁)/a} ((t − b₁)/a) e^{−(t−b₁)²/(2a²)} dν(t) e₁`, `λ` the
`e₁`-component of `ξ₁ = s ξ₀ s̄`. -/
theorem morletPairing_lineSignal (ha : 0 < a) (ξ₀ : ℝ³) (ν : Measure ℝ) (b₁ : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) (lineSignal ν 𝐞₁) a (b₁ • 𝐞₁) s =
      (((a ^ ((3 : ℝ) / 2))⁻¹ : ℝ) * ∫ t, morletProfile (spinSandwich s ξ₀ 0) ((t - b₁) / a) ∂ν) •
        cliffordVecCL 3 𝐞₁ := by
  rw [cliffordSpinWaveletMeasurePairing_lineSignal (continuous_cliffordMorletWavelet 1 ξ₀), ← integral_const_mul,
    ← integral_smul_const]
  congr 1; funext t
  have hy : a⁻¹ • (t • 𝐞₁ - b₁ • 𝐞₁) = ((t - b₁) / a) • 𝐞₁ := by
    rw [← sub_smul, smul_smul, div_eq_inv_mul]
  have hm : a ^ (-((3 : ℕ) : ℝ) / 2) = (a ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -((3 : ℕ) : ℝ) / 2 = -((3 : ℝ) / 2) by push_cast; ring, Real.rpow_neg ha.le]
  have hn : ‖((t - b₁) / a) • 𝐞₁‖ ^ 2 = ((t - b₁) / a) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; simp
  rw [cliffordSpinWaveletFamily_cliffordMorletWavelet_one, hy, hm, map_smul, real_inner_smul_right,
    EuclideanSpace.inner_single_right, hn, morletProfile, ← Complex.coe_smul, ← Complex.coe_smul ((t - b₁) / a),
    smul_smul, smul_smul]
  congr 1
  simp only [one_mul, starRingEnd_apply, star_trivial]
  push_cast
  ring_nf

/-- `a^{−3/2} · a = a^{−1/2}`. -/
theorem inv_rpow_three_halves_mul (ha : 0 < a) : (a ^ ((3 : ℝ) / 2))⁻¹ * a = (√a)⁻¹ := by
  have hs0 : 0 < √a := Real.sqrt_pos.2 ha
  rw [rpow_three_halves ha.le]
  field_simp

/-- **[BS02b, §4.1]**: the infinite rod along the `x`-axis,
`G_1^{(1)}(a, b_1e_1, s) = a^{−1/2} ĝ(−λ) e₁`, `g(u) = u e^{−u²/2}`, `ĝ(−λ) = i√(2π) λ e^{−λ²/2}`. -/
theorem morletPairing_rodSignal (ha : 0 < a) (ξ₀ : ℝ³) (b₁ : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) rodSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ : ℝ) * ∫ u, morletProfile (spinSandwich s ξ₀ 0) u) • cliffordVecCL 3 𝐞₁ := by
  rw [rodSignal, morletPairing_lineSignal ha, integral_comp_sub_div_eq_smul _ ha, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_rpow_three_halves_mul ha]

/-- **[BS02b, §4.2]**: the semi-infinite rod along the `x`-axis,
`G_1^{(3)}(a, b_1e_1, s) = e₁ a^{−1/2} ∫_{−b_1/a}^∞ e^{iλu} e^{−u²/2} u du`. -/
theorem morletPairing_halfRodSignal (ha : 0 < a) (ξ₀ : ℝ³) (b₁ : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ : ℝ) * ∫ u in Ioi (-b₁ / a), morletProfile (spinSandwich s ξ₀ 0) u) • cliffordVecCL 3 𝐞₁ := by
  rw [halfRodSignal, morletPairing_lineSignal ha, setIntegral_Ioi_comp_sub_div _ ha, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, inv_rpow_three_halves_mul ha]

/-- **[BS02b, §4.3]**: the rod on `[−1, 1]` along the `x`-axis,
`G_1^{(4)}(a, b_1e_1, s) = e₁ a^{−1/2} ∫_{(−1−b_1)/a}^{(1−b_1)/a} e^{iλu} e^{−u²/2} u du`. -/
theorem morletPairing_segmentSignal (ha : 0 < a) (ξ₀ : ℝ³) (b₁ : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) segmentSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ : ℝ) * ∫ u in (-1 - b₁) / a..(1 - b₁) / a, morletProfile (spinSandwich s ξ₀ 0) u) •
        cliffordVecCL 3 𝐞₁ := by
  rw [segmentSignal, morletPairing_lineSignal ha, setIntegral_Icc_comp_sub_div _ ha, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, inv_rpow_three_halves_mul ha]

/-- **[BS02b, §4.2]**: `G_1^{(3)}(a, b_1e_1, s) → 0` as `b_1 → −∞`. -/
theorem tendsto_morletPairing_halfRodSignal_atBot (ha : 0 < a) (ξ₀ : ℝ³) (s : Spin₃) :
    Tendsto (fun b₁ : ℝ => cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
      (b₁ • 𝐞₁) s) atBot (𝓝 0) := by
  simp_rw [morletPairing_halfRodSignal ha]
  have h : Tendsto (fun b₁ : ℝ => ∫ u in Ioi (-b₁ / a), morletProfile (spinSandwich s ξ₀ 0) u) atBot (𝓝 0) :=
    tendsto_integral_Ioi_zero ((tendsto_neg_atBot_atTop).atTop_div_const ha)
  have hc : Continuous fun z : ℂ => ((((√a)⁻¹ : ℝ) : ℂ) * z) • cliffordVecCL 3 𝐞₁ := by fun_prop
  simpa only [Function.comp_def, mul_zero, zero_smul] using (hc.tendsto 0).comp h

/-- **[BS02b, §4.2]**: `G_1^{(3)}(a, b_1e_1, s) → e₁ a^{−1/2} i√(2π) λ e^{−λ²/2}` as `b_1 → +∞`. -/
theorem tendsto_morletPairing_halfRodSignal_atTop (ha : 0 < a) (ξ₀ : ℝ³) (s : Spin₃) :
    Tendsto (fun b₁ : ℝ => cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
      (b₁ • 𝐞₁) s) atTop
      (𝓝 ((((√a)⁻¹ : ℝ) * (Complex.I * √(2 * π) * spinSandwich s ξ₀ 0 * rexp (-(spinSandwich s ξ₀ 0 ^ 2) / 2))) •
        cliffordVecCL 3 𝐞₁)) := by
  simp_rw [morletPairing_halfRodSignal ha]
  rw [← (integral_morletProfile _).2]
  have h := (tendsto_setIntegral_Ioi_atBot (integrable_morletProfile (spinSandwich s ξ₀ 0))).comp
    ((tendsto_neg_atTop_atBot).atBot_div_const ha)
  have hc : Continuous fun z : ℂ => ((((√a)⁻¹ : ℝ) : ℂ) * z) • cliffordVecCL 3 𝐞₁ := by fun_prop
  simpa only [Function.comp_def] using (hc.tendsto (∫ u, morletProfile (spinSandwich s ξ₀ 0) u)).comp h

/-- The infinite rod with `ξ₁ = λe₁`: `G_1^{(1)}(a, b_1e_1, s) = a^{−1/2} ĝ(−λ) e₁`,
`ĝ(ξ) = ∫ e^{−iξu} u e^{−u²/2} du`. -/
theorem morletPairing_rodSignal_parallel (ha : 0 < a) {ξ₀ : ℝ³} {l : ℝ} {s : Spin₃}
    (h : spinSandwich s ξ₀ = l • 𝐞₁) (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) rodSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ : ℝ) * waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-l)) • cliffordVecCL 3 𝐞₁ := by
  rw [morletPairing_rodSignal ha, h, (integral_morletProfile _).1]
  simp

/-- The infinite rod with `ξ₁ = μe₂ + νe₃` perpendicular to the `x`-axis: `G_1^{(1)}(a, b_1e_1, s) = 0`. -/
theorem morletPairing_rodSignal_perp (ha : 0 < a) {ξ₀ : ℝ³} {μ ν : ℝ} {s : Spin₃}
    (h : spinSandwich s ξ₀ = μ • 𝐞₂ + ν • 𝐞₃) (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) rodSignal a (b₁ • 𝐞₁) s = 0 := by
  rw [morletPairing_rodSignal ha, h, (integral_morletProfile _).2]
  simp

/-- `ĝ(−λ) = i√(2π) λ e^{−λ²/2} ≠ 0` for `λ ≠ 0`: the transform of the infinite rod with `ξ₁ = λe₁` is
a non-vanishing constant along the `x`-axis. -/
theorem waveletFourier_morlet_ne_zero {l : ℝ} (hl : l ≠ 0) :
    waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-l) ≠ 0 := by
  rw [← (integral_morletProfile l).1, (integral_morletProfile l).2]
  have h2 : (√(2 * π) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero h2) (Complex.ofReal_ne_zero.2 hl))
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- `e₁ ≠ 0` in `ℂ₃`. -/
theorem cliffordVecCL_single_zero_ne_zero : cliffordVecCL 3 𝐞₁ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cliffordVecCL_single_zero]; exact one_ne_zero

/-- `e₁` is not a multiple of `1` in `ℂ₃`. -/
theorem smul_cliffordVecCL_single_zero_ne {c : ℂ} (hc : c ≠ 0) : c • cliffordVecCL 3 𝐞₁ ≠ c • cliffordC 3 1 := by
  intro h
  have h1 := smul_right_injective _ hc h
  have h2 := congrArg (cliffordDagger 3) h1
  rw [cliffordDagger_cliffordVecCL, cliffordDagger_cliffordC, cliffordConj_one, h1, neg_eq_iff_add_eq_zero, ← two_smul ℝ,
    smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · have := norm_cliffordC_one (m := 3)
    rw [h2, norm_zero] at this
    exact zero_ne_one this

/-- The infinite rod with the printed scalar value `a^{−1/2} ĝ(−λ)`, without `e₁`: false for `ξ₀ = e₁`,
`s = 1`, `a = 1`, `b₁ = 0`. -/
theorem not_morletPairing_rodSignal_printed :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ (l b₁ : ℝ) (s : Spin₃), spinSandwich s ξ₀ = l • 𝐞₁ →
      cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) rodSignal a (b₁ • 𝐞₁) s =
        (((√a)⁻¹ : ℝ) * waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-l)) • cliffordC 3 1 := by
  intro h
  have hs : spinSandwich (1 : Spin₃) 𝐞₁ = (1 : ℝ) • 𝐞₁ := by rw [spinSandwich_one, one_smul]
  have h1 := h 𝐞₁ 1 one_pos 1 0 1 hs
  rw [morletPairing_rodSignal_parallel one_pos hs] at h1
  refine smul_cliffordVecCL_single_zero_ne ?_ h1
  simpa using waveletFourier_morlet_ne_zero one_ne_zero

/-- The semi-infinite rod with `ξ₁` perpendicular to the `x`-axis (`λ = 0`):
`G_1^{(3)}(a, b_1e_1, s) = e₁ a^{−1/2} e^{−b_1²/(2a²)}`. -/
theorem morletPairing_halfRodSignal_perp (ha : 0 < a) {ξ₀ : ℝ³} {s : Spin₃} (h : spinSandwich s ξ₀ 0 = 0)
    (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ * rexp (-b₁ ^ 2 / (2 * a ^ 2)) : ℝ) : ℂ) • cliffordVecCL 3 𝐞₁ := by
  rw [morletPairing_halfRodSignal ha, h, setIntegral_Ioi_morletProfile_zero]
  congr 2
  push_cast
  congr 2
  field_simp

/-- The sharp peak at `b₁ = 0` for `λ = 0`. -/
theorem morletPairing_halfRodSignal_perp_peak (ha : 0 < a) {ξ₀ : ℝ³} {s : Spin₃} (h : spinSandwich s ξ₀ 0 = 0) :
    IsMaxOn (fun b₁ : ℝ => ‖cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
      (b₁ • 𝐞₁) s‖) univ 0 := by
  have hn : ∀ b₁ : ℝ, ‖cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
      (b₁ • 𝐞₁) s‖ = (√a)⁻¹ * rexp (-b₁ ^ 2 / (2 * a ^ 2)) := fun b₁ => by
    rw [morletPairing_halfRodSignal_perp ha h, norm_smul, norm_cliffordVecCL_single_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine isMaxOn_iff.2 fun t _ => ?_
  rw [hn, hn]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_pos.2 (Real.sqrt_pos.2 ha)).le
  have : 0 ≤ t ^ 2 / (2 * a ^ 2) := by positivity
  rw [show -(0 : ℝ) ^ 2 / (2 * a ^ 2) = 0 by ring, neg_div]
  linarith

/-- The printed limit `e₁ i√(π/(2a)) λ e^{−λ²/2}` of `G_1^{(3)}(a, b_1e_1, s)` as `b₁ → +∞`, for
`√(2π/a)`: false for `ξ₀ = e₁`, `s = 1`, `a = 1`. -/
theorem not_tendsto_morletPairing_halfRodSignal_printed :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ s : Spin₃,
      Tendsto (fun b₁ : ℝ => cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
        (b₁ • 𝐞₁) s) atTop
        (𝓝 ((Complex.I * √(π / (2 * a)) * spinSandwich s ξ₀ 0 * rexp (-(spinSandwich s ξ₀ 0 ^ 2) / 2)) •
          cliffordVecCL 3 𝐞₁)) := by
  intro h
  have h1 := tendsto_nhds_unique (h 𝐞₁ 1 one_pos 1) (tendsto_morletPairing_halfRodSignal_atTop one_pos 𝐞₁ 1)
  have hk : spinSandwich (1 : Spin₃) 𝐞₁ 0 = 1 := by rw [spinSandwich_one]; simp
  rw [hk] at h1
  have h2 := congrArg norm (smul_left_injective ℂ cliffordVecCL_single_zero_ne_zero h1)
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_one, inv_one, one_mul,
    abs_one, mul_one, abs_of_pos (Real.exp_pos _), Real.sqrt_nonneg, abs_of_nonneg] at h2
  have he := Real.exp_pos (-(1 : ℝ) ^ 2 / 2)
  have h5 := mul_right_cancel₀ he.ne' h2
  have hπ : 0 < π := Real.pi_pos
  have := congrArg (fun x => x ^ 2) h5
  simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ π / 2), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
    at this
  linarith

/-- The rod on `[−1, 1]` with `ξ₁` perpendicular to the `x`-axis (`λ = 0`):
`G_1^{(4)}(a, b_1e_1, s) = e₁ a^{−1/2} (e^{−(b_1+1)²/(2a²)} − e^{−(b_1−1)²/(2a²)})`. -/
theorem morletPairing_segmentSignal_perp (ha : 0 < a) {ξ₀ : ℝ³} {s : Spin₃} (h : spinSandwich s ξ₀ 0 = 0)
    (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) segmentSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ * (rexp (-(b₁ + 1) ^ 2 / (2 * a ^ 2)) - rexp (-(b₁ - 1) ^ 2 / (2 * a ^ 2))) : ℝ) : ℂ) •
        cliffordVecCL 3 𝐞₁ := by
  rw [morletPairing_segmentSignal ha, h, intervalIntegral_morletProfile_zero]
  congr 2
  push_cast
  congr 3 <;> field_simp <;> ring

/-- The rod on `[−1, 1]` with the printed lower limit `−(−1 − b₁)/a` for `(−1 − b₁)/a`: false for
`ξ₀ = e₁`, `s = 1`, `a = 1`, `b₁ = 0`. -/
theorem not_morletPairing_segmentSignal_printed :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ (b₁ : ℝ) (s : Spin₃),
      cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) segmentSignal a (b₁ • 𝐞₁) s =
        (((√a)⁻¹ : ℝ) * ∫ u in -((-1 - b₁) / a)..(1 - b₁) / a, morletProfile (spinSandwich s ξ₀ 0) u) •
          cliffordVecCL 3 𝐞₁ := by
  intro h
  have h1 := h 𝐞₁ 1 one_pos 0 1
  have hk : spinSandwich (1 : Spin₃) 𝐞₁ 0 = 1 := by rw [spinSandwich_one]; simp
  rw [morletPairing_segmentSignal one_pos, hk] at h1
  have h2 := smul_left_injective ℂ cliffordVecCL_single_zero_ne_zero h1
  simp only [Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul, sub_zero, div_one, neg_neg,
    intervalIntegral.integral_same] at h2
  exact intervalIntegral_morletProfile_one_ne_zero h2

/-- The displayed transform without the conjugation differs from the transform `⟨Ψ₁^{a,b,s}, f⟩`: for
`ξ₀ = e₂`, `s = 1`, `a = 1` the semi-infinite rod at the origin. -/
theorem not_morletTransform_halfRodSignal_eq_pairing :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ (b : ℝ³) (s : Spin₃),
      cliffordSpinWaveletMeasureTransform (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a b s =
        cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a b s := by
  intro h
  have h0 : spinSandwich (1 : Spin₃) 𝐞₂ 0 = 0 := by rw [spinSandwich_one]; simp
  have h1 := h 𝐞₂ 1 one_pos ((0 : ℝ) • 𝐞₁) 1
  rw [cliffordSpinWaveletMeasureTransform_eq_dagger, morletPairing_halfRodSignal_perp one_pos h0, cliffordDagger_smul,
    Complex.conj_ofReal, cliffordDagger_cliffordVecCL, smul_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ,
    smul_eq_zero, smul_eq_zero] at h1
  rcases h1 with h1 | h1 | h1
  · norm_num at h1
  · simp at h1
  · exact cliffordVecCL_single_zero_ne_zero h1

end Morlet

end CliffordAnalysis
