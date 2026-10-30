/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.DiagonalSpectralFamily
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The functional calculus and spectral measures of a diagonal operator

For an internal Hilbert sum `E = ⨁̂ₖ Vₖ` and real numbers `μₖ`, the diagonal operator `T x = ∑ₖ μₖ Pₖ x`
(`Analysis/DiagonalOperator.lean`) has the bounded functional calculus `φ(T) x = ∑ₖ φ(μₖ) Pₖ x` for bounded
`φ : ℝ → ℝ` (`diagonalCalc`), and each `x` has the spectral measure `μₓ = ∑ₖ ‖Pₖ x‖² δ_{μₖ}`
(`spectralMeasure`). They realize `T = ∫ λ dU_λ` [DSS92, II.1.3, p. 166] for the spectral family
`U_λ = 1_{(−∞, λ]}(T)` of `Analysis/DiagonalSpectralFamily.lean`:

* `starProjection_diagonalCalc`, `norm_diagonalCalc_le`, `diagonalCalc_mul`, `diagonalCalc_one`,
  `inner_diagonalCalc_left` — `Pⱼ φ(T) x = φ(μⱼ) Pⱼ x`, `‖φ(T) x‖ ≤ C ‖x‖` for `|φ| ≤ C`,
  `(φψ)(T) = φ(T) ψ(T)`, `1(T) = 1`, `φ(T)` symmetric.
* `spectralFamily_eq_diagonalCalc` — `U_λ = 1_{(−∞, λ]}(T)`.
* `spectralMeasure_apply`, `spectralMeasure_univ`, `spectralMeasure_Iic` —
  `μₓ(B) = ‖1_B(T) x‖²`, `μₓ(ℝ) = ‖x‖²`, `μₓ((−∞, λ]) = ‖U_λ x‖²`.
* `integral_spectralMeasure` — **`⟪φ(T) x, x⟫ = ∫ φ dμₓ`** for bounded measurable `φ`.
* `integral_id_spectralMeasure` — **`⟪T x, x⟫ = ∫ λ dμₓ(λ)`** for `x` in the domain of `T`: the form
  `⟪T x, x⟫ = ∫ λ d⟪U_λ x, x⟫` of `T = ∫ λ dU_λ`.

Free of Clifford analysis; the spherical Dirac operator is the case of
`Spherical/SphericalDiracSpectralFamily.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

namespace CliffordAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (V : ι → Submodule ℝ E) [∀ k, (V k).HasOrthogonalProjection]

/-- The terms `φ(μₖ) Pₖ x`. -/
def calcTerm (μ : ι → ℝ) (φ : ℝ → ℝ) (x : E) (k : ι) : E := φ (μ k) • (V k).starProjection x

theorem calcTerm_mem (μ : ι → ℝ) (φ : ℝ → ℝ) (x : E) (k : ι) : calcTerm V μ φ x k ∈ V k :=
  Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

/-- **The functional calculus** `φ(T) x = ∑ₖ φ(μₖ) Pₖ x`. -/
def diagonalCalc (μ : ι → ℝ) (φ : ℝ → ℝ) (x : E) : E := ∑' k, calcTerm V μ φ x k

/-- **The spectral measure** `μₓ = ∑ₖ ‖Pₖ x‖² δ_{μₖ}` of `x`. -/
def spectralMeasure (μ : ι → ℝ) (x : E) : Measure ℝ :=
  Measure.sum fun k => ENNReal.ofReal (‖(V k).starProjection x‖ ^ 2) • Measure.dirac (μ k)

theorem abs_indicator_one_le (B : Set ℝ) (t : ℝ) : |B.indicator (fun _ => (1 : ℝ)) t| ≤ 1 := by
  by_cases h : t ∈ B <;> simp [h]

theorem spectralMeasure_apply_eq_tsum (μ : ι → ℝ) {B : Set ℝ} (hB : MeasurableSet B) (x : E) :
    spectralMeasure V μ x B =
      ∑' k, ENNReal.ofReal (B.indicator (fun _ => (1 : ℝ)) (μ k) ^ 2 * ‖(V k).starProjection x‖ ^ 2) := by
  rw [spectralMeasure, Measure.sum_apply _ hB]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
  by_cases h : μ k ∈ B <;> simp [h]

theorem integral_smul_dirac {f : ℝ → ℝ} (c : ℝ) (hc : 0 ≤ c) (a : ℝ) :
    ∫ t, f t ∂(ENNReal.ofReal c • Measure.dirac a) = c * f a := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- `∫ f dμₓ = ∑ₖ ‖Pₖ x‖² f(μₖ)` for `f` integrable for `μₓ`. -/
theorem hasSum_integral_spectralMeasure (μ : ι → ℝ) {x : E} {f : ℝ → ℝ} (hf : Integrable f (spectralMeasure V μ x)) :
    HasSum (fun k => ‖(V k).starProjection x‖ ^ 2 * f (μ k)) (∫ t, f t ∂(spectralMeasure V μ x)) := by
  exact (hasSum_integral_measure (μ := fun k =>
    ENNReal.ofReal (‖(V k).starProjection x‖ ^ 2) • Measure.dirac (μ k)) hf).congr_fun fun k => by
    rw [integral_smul_dirac _ (by positivity)]

variable [CompleteSpace E] {V} (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) (μ : ι → ℝ)
include hH

theorem summable_calcTerm {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (x : E) :
    Summable (calcTerm V μ φ x) := by
  have hP := (hasSum_norm_sq_starProjection_of_isHilbertSum hH x).summable
  have h := (hH.OrthogonalFamily.summable_iff_norm_sq_summable fun k =>
    (⟨calcTerm V μ φ x k, calcTerm_mem V μ φ x k⟩ : V k)).2
    ((hP.mul_left (C ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun k => by
      show ‖calcTerm V μ φ x k‖ ^ 2 ≤ _
      simp only [calcTerm, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hφ _) 2) (by positivity))
  simpa using h

theorem hasSum_diagonalCalc {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (x : E) :
    HasSum (calcTerm V μ φ x) (diagonalCalc V μ φ x) :=
  (summable_calcTerm hH μ hφ x).hasSum

/-- `Pⱼ φ(T) x = φ(μⱼ) Pⱼ x`. -/
theorem starProjection_diagonalCalc {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (x : E) (j : ι) :
    (V j).starProjection (diagonalCalc V μ φ x) = φ (μ j) • (V j).starProjection x :=
  starProjection_eq_of_hasSum hH.OrthogonalFamily (calcTerm_mem V μ φ x) (hasSum_diagonalCalc hH μ hφ x) j

/-- Parseval for `φ(T) x`. -/
theorem hasSum_norm_sq_diagonalCalc {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (x : E) :
    HasSum (fun k => φ (μ k) ^ 2 * ‖(V k).starProjection x‖ ^ 2) (‖diagonalCalc V μ φ x‖ ^ 2) := by
  simpa only [starProjection_diagonalCalc hH μ hφ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    using hasSum_norm_sq_starProjection_of_isHilbertSum hH (diagonalCalc V μ φ x)

/-- **`‖φ(T) x‖ ≤ C ‖x‖`** for `|φ| ≤ C`. -/
theorem norm_diagonalCalc_le {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (x : E) :
    ‖diagonalCalc V μ φ x‖ ≤ C * ‖x‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have h1 := hasSum_norm_sq_diagonalCalc hH μ hφ x
  have h2 := (hasSum_norm_sq_starProjection_of_isHilbertSum hH x).mul_left (C ^ 2)
  have hle : ‖diagonalCalc V μ φ x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact hasSum_le (fun k => mul_le_mul_of_nonneg_right
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ _) 2) (by positivity)) h1 h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hle

/-- **`(φψ)(T) = φ(T) ψ(T)`**. -/
theorem diagonalCalc_mul {φ ψ : ℝ → ℝ} {C D : ℝ} (hφ : ∀ t, |φ t| ≤ C) (hψ : ∀ t, |ψ t| ≤ D) (x : E) :
    diagonalCalc V μ (fun t => φ t * ψ t) x = diagonalCalc V μ φ (diagonalCalc V μ ψ x) := by
  have hφψ : ∀ t, |φ t * ψ t| ≤ C * D := fun t => by
    rw [abs_mul]
    exact mul_le_mul (hφ t) (hψ t) (abs_nonneg _) ((abs_nonneg _).trans (hφ t))
  refine eq_of_starProjection_eq hH fun j => ?_
  rw [starProjection_diagonalCalc hH μ hφψ, starProjection_diagonalCalc hH μ hφ,
    starProjection_diagonalCalc hH μ hψ, smul_smul]

/-- `1(T) = 1`. -/
theorem diagonalCalc_one (x : E) : diagonalCalc V μ (fun _ => 1) x = x := by
  refine eq_of_starProjection_eq hH fun j => ?_
  rw [starProjection_diagonalCalc hH μ (C := 1) (fun _ => by simp), one_smul]

/-- **`φ(T)` is symmetric**: `⟪φ(T) x, y⟫ = ⟪x, φ(T) y⟫`. -/
theorem inner_diagonalCalc_left {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (x y : E) :
    inner ℝ (diagonalCalc V μ φ x) y = inner ℝ x (diagonalCalc V μ φ y) := by
  have h1 := hasSum_inner_starProjection_of_isHilbertSum hH (diagonalCalc V μ φ x) y
  have h2 := hasSum_inner_starProjection_of_isHilbertSum hH x (diagonalCalc V μ φ y)
  simp only [starProjection_diagonalCalc hH μ hφ, inner_smul_left, inner_smul_right,
    conj_trivial] at h1 h2
  exact h1.unique h2

/-- **`U_λ = 1_{(−∞, λ]}(T)`**. -/
theorem spectralFamily_eq_diagonalCalc (lam : ℝ) (x : E) :
    spectralFamily V μ lam x = diagonalCalc V μ ((Set.Iic lam).indicator fun _ => 1) x := by
  refine eq_of_starProjection_eq hH fun j => ?_
  rw [starProjection_spectralFamily hH, starProjection_diagonalCalc hH μ (abs_indicator_one_le _), spectralTerm]
  by_cases h : μ j ≤ lam <;> simp [h, Set.indicator, Set.mem_Iic]

/-! ### The spectral measure -/

/-- **`μₓ(B) = ‖1_B(T) x‖²`** for measurable `B`. -/
theorem spectralMeasure_apply {B : Set ℝ} (hB : MeasurableSet B) (x : E) :
    spectralMeasure V μ x B = ENNReal.ofReal (‖diagonalCalc V μ (B.indicator fun _ => 1) x‖ ^ 2) := by
  have h := hasSum_norm_sq_diagonalCalc hH μ (abs_indicator_one_le B) x
  rw [spectralMeasure_apply_eq_tsum V μ hB, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]

/-- `μₓ(ℝ) = ‖x‖²`: the spectral measure is finite. -/
theorem spectralMeasure_univ (x : E) : spectralMeasure V μ x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [spectralMeasure_apply hH μ MeasurableSet.univ, Set.indicator_univ, diagonalCalc_one hH μ]

theorem isFiniteMeasure_spectralMeasure (x : E) : IsFiniteMeasure (spectralMeasure V μ x) :=
  ⟨by rw [spectralMeasure_univ hH μ]; exact ENNReal.ofReal_lt_top⟩

/-- **`μₓ((−∞, λ]) = ‖U_λ x‖²`**: the spectral measure is `d‖U_λ x‖² = d⟪U_λ x, x⟫`. -/
theorem spectralMeasure_Iic (lam : ℝ) (x : E) :
    spectralMeasure V μ x (Set.Iic lam) = ENNReal.ofReal (‖spectralFamily V μ lam x‖ ^ 2) := by
  rw [spectralMeasure_apply hH μ measurableSet_Iic, spectralFamily_eq_diagonalCalc hH μ]

/-- **`⟪φ(T) x, x⟫ = ∫ φ dμₓ`** for bounded measurable `φ`. -/
theorem integral_spectralMeasure {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (hφm : Measurable φ) (x : E) :
    ∫ t, φ t ∂(spectralMeasure V μ x) = inner ℝ (diagonalCalc V μ φ x) x := by
  have := isFiniteMeasure_spectralMeasure hH μ x
  have hint : Integrable φ (spectralMeasure V μ x) :=
    Integrable.of_bound hφm.aestronglyMeasurable C (Eventually.of_forall fun t =>
      (Real.norm_eq_abs _).trans_le (hφ t))
  have h1 := hasSum_integral_spectralMeasure V μ hint
  have h2 := hasSum_inner_starProjection_of_isHilbertSum hH (diagonalCalc V μ φ x) x
  simp only [starProjection_diagonalCalc hH μ hφ, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq] at h2
  exact h1.unique (h2.congr_fun fun k => by ring)

/-- **`⟪T x, x⟫ = ∫ λ dμₓ(λ)`** for `x` in the domain of `T`, the weak form of `T = ∫ λ dU_λ`
[DSS92, II.1.3, p. 166]: `λ` is `μₓ`-integrable, `∑ₖ |μₖ| ‖Pₖ x‖² ≤ ½ ∑ₖ (μₖ² + 1) ‖Pₖ x‖² < ∞`. -/
theorem integral_id_spectralMeasure (x : (diagonalOperator hH.OrthogonalFamily μ).domain) :
    ∫ t, t ∂(spectralMeasure V μ (x : E)) = inner ℝ (diagonalOperator hH.OrthogonalFamily μ x) (x : E) := by
  have hP := (hasSum_norm_sq_starProjection_of_isHilbertSum hH (x : E)).summable
  have hD : Summable fun k => ‖μ k • (V k).starProjection (x : E)‖ ^ 2 := x.2
  have habs : Summable fun k => |μ k| * ‖(V k).starProjection (x : E)‖ ^ 2 :=
    ((hD.add hP).mul_left (1 / 2)).of_nonneg_of_le (fun _ => by positivity) fun k => by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg (|μ k| - 1), sq_nonneg ‖(V k).starProjection (x : E)‖, abs_nonneg (μ k),
        sq_abs (μ k)]
  have hint : Integrable (fun t : ℝ => t) (spectralMeasure V μ (x : E)) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, spectralMeasure, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have : ∀ k, ENNReal.ofReal (‖(V k).starProjection (x : E)‖ ^ 2) * ‖μ k‖ₑ =
        ENNReal.ofReal (|μ k| * ‖(V k).starProjection (x : E)‖ ^ 2) := fun k => by
      rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    simp only [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) habs]
    exact ENNReal.ofReal_lt_top
  have h1 := hasSum_integral_spectralMeasure V μ hint
  have h2 := hasSum_inner_starProjection_of_isHilbertSum hH (diagonalOperator hH.OrthogonalFamily μ x) (x : E)
  simp only [starProjection_diagonalOperator, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq] at h2
  exact h1.unique (h2.congr_fun fun k => by ring)

omit [CompleteSpace E] hH in
/-- **The spectral measure of `φ(T)` is the image of that of `T`**: `μₓ^{φ∘μ} = φ_* μₓ^μ`. -/
theorem spectralMeasure_comp {φ : ℝ → ℝ} (hφ : Measurable φ) (x : E) :
    spectralMeasure V (φ ∘ μ) x = (spectralMeasure V μ x).map φ := by
  rw [spectralMeasure, spectralMeasure, Measure.map_sum hφ.aemeasurable]
  congr 1
  funext k
  rw [Measure.map_smul, Measure.map_dirac' hφ]
  exacts [rfl, hφ.aemeasurable]

/-- **`⟪φ(T) x, x⟫ = ∫ φ dμₓ`** for measurable `φ` and `x` in the domain of the diagonal operator
`φ(T)` with eigenvalues `φ(μₖ)`, `φ` unbounded allowed: the weak form of `φ(T) = ∫ φ(λ) dU_λ`. -/
theorem integral_comp_spectralMeasure {φ : ℝ → ℝ} (hφ : Measurable φ)
    (x : (diagonalOperator hH.OrthogonalFamily (φ ∘ μ)).domain) :
    ∫ t, φ t ∂(spectralMeasure V μ (x : E)) =
      inner ℝ (diagonalOperator hH.OrthogonalFamily (φ ∘ μ) x) (x : E) := by
  rw [← integral_id_spectralMeasure hH (φ ∘ μ) x, spectralMeasure_comp μ hφ]
  exact (integral_map hφ.aemeasurable (f := fun t : ℝ => t)
    measurable_id.aestronglyMeasurable).symm

/-- **The spectral family of `φ(T)`** is `1_{φ ≤ ν}(T)`: `V_ν = ∑_{φ(μₖ) ≤ ν} Pₖ`. -/
theorem spectralFamily_comp (φ : ℝ → ℝ) (nu : ℝ) (x : E) :
    spectralFamily V (φ ∘ μ) nu x = diagonalCalc V μ ((φ ⁻¹' Set.Iic nu).indicator fun _ => 1) x := by
  rw [spectralFamily_eq_diagonalCalc hH]
  simp only [diagonalCalc, calcTerm, Function.comp_apply]
  rfl

end CliffordAnalysis
