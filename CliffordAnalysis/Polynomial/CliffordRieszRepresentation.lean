/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordMeasures
public import CliffordAnalysis.Polynomial.CliffordModuleDuals
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed


/-!
# The Riesz representation of bounded functionals on `C⁰(K;A)`

[BDS82, 3.3, Theorem, p. 24; 3.4, p. 25], for `A = Cl_{0,n}`, completing
`CliffordAnalysis.Polynomial.CliffordMeasures` (3.1, 3.2 and the compact exhaustion of 3.4).

## The classical result: signed functionals on `C⁰(K;ℝ)`

The source rests 3.3 on "a classical result", the representation of the real dual `C⁰'(K;ℝ)` by
real measures; mathlib has the Riesz–Markov–Kakutani theorem for positive functionals only. For
a compact space `X` and a bounded real functional `Λ` on `C(X, ℝ)`, the positive part
`Λ⁺ f = sup {Λ g : 0 ≤ g ≤ f}`, `f ≥ 0` (`functionalPosPart`), is finite, additive and positively
homogeneous on the cone (`functionalPosPart_add`, `functionalPosPart_smul`; the split
`g = g ∧ f₁ + (g − g ∧ f₁)` gives additivity), so `Λ⁺` and `Λ⁻ = Λ⁺ − Λ` are positive
`ℝ≥0`-linear functionals on `C(X, ℝ≥0)` (`functionalPosPartLinear`, `functionalNegPartLinear`).
Mathlib's Riesz–Markov–Kakutani theorem turns them into finite regular measures `μ⁺`, `μ⁻`, and
`f = f⁺ − f⁻` gives `Λ f = ∫ f dμ⁺ − ∫ f dμ⁻` (`exists_measure_sub_measure`), that is
`Λ f = ∫ f dμ` for the signed measure `μ = μ⁺ − μ⁻` (`exists_signedMeasure_eq_integral`). On a
compact metrizable space a signed measure is determined by its integrals of continuous functions
(`signedMeasure_ext_of_integral_eq`), through the Jordan decompositions and mathlib's uniqueness
of finite Borel measures.

## `C⁰(K;A)` and the theorem of 3.3

`C⁰(K;A) = ∏_A C⁰(K;ℝ)` is the left `A`-module of `A`-valued functions with continuous
components (`cliffordContinuousFunctions`), `f = ∑_A e_A f_A` with `f_A e_∅` the real function
`f_A` (`eq_sum_smul_scalarCliffordFunction`); a left `A`-linear `T` is bounded when
`|⟨T, f⟩|₀ ≤ C ‖f‖`, `‖f‖ = sup_K |f(x)|₀` (`IsBoundedCliffordContinuousFunctional`). Its components
`τ_B(g) = ⟨T, g e_∅⟩_B` are bounded real functionals, `|τ_B g| ≤ 2^{n/2} C ‖g‖`
(`abs_cliffordComponentFunctional_le`); with `τ_B g = ∫ g dμ_B`,

`⟨T, f⟩ = ∑_A e_A ⟨T, f_A e_∅⟩ = ∑_{A,B} e_A e_B ∫ f_A dμ_B = ∫ f dμ`,

**the Riesz representation theorem** (`exists_cliffordMeasureIntegral_eq`), every `f ∈ C⁰(K;A)`
being `μ`-integrable. On a compact metrizable `K` the `A`-valued measure is unique
(`cliffordMeasure_eq_of_cliffordMeasureIntegral_eq`, `existsUnique_cliffordMeasureIntegral_eq`):
`∫ g e_∅ dμ = ∑_B (∫ g dμ_B) e_B` (`cliffordMeasureIntegral_smul_one`) recovers each `μ_B`.

## Functionals bounded by `p_K` [BDS82, 3.4, p. 25]

For `T` on `C⁰(X;A)` with `|⟨T, f⟩|₀ ≤ C p_K(f)`, `K` compact in a normal Hausdorff space, `⟨T, f⟩`
depends on `f|_K` only (`eq_of_cliffordRestrict_eq`), every element of `C⁰(K;A)` is a restriction
(`cliffordRestrict_surjective`, Tietze's theorem componentwise), and the induced functional on
`C⁰(K;A)` has the same bound (`isBounded_cliffordRestrictFunctional`); by 3.3,
`⟨T, f⟩ = ∫_K f dμ` for an `A`-valued measure `μ` on `K`
(`exists_cliffordMeasureIntegral_restrict_eq`). With `X = Ω` open in `ℝ^r` and `K = K_s`
(`exists_exhaustionSet_bound`) this is the last statement of 3.4.

Deviations. `K` is a compact space and the measures live on `K`, not on `ℝ^r` with support in
`K`; the uniqueness of 3.3 is proved for a metrizable `K`, as every compact `K ⊂ ℝ^r` is. The real
measures are mathlib's signed measures, so finite. The source uses Proposition 2.9 (`T` through
one real trace); here `T` is recovered from the components `τ_B`, which is the same reduction
written in coordinates. In 3.4 the source extends `T` from `C⁰(Ω;A)` to `C⁰(K_s;A)` by the
Hahn–Banach theorem, although `C⁰(Ω;A)` is not a submodule of `C⁰(K_s;A)`; here the functional is
passed through the restriction map, onto by Tietze's theorem, so no extension is needed.
-/

@[expose] public section

open MeasureTheory CompactlySupportedContinuousMap
open scoped NNReal ENNReal CompactlySupported

noncomputable section

namespace CliffordAnalysis

section Real

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The positive part `Λ⁺ f = sup {Λ g : 0 ≤ g ≤ f}` of a bounded real functional on `C(X, ℝ)`,
meaningful for `f ≥ 0`: the Jordan decomposition behind the "classical result" of
[BDS82, 3.3, p. 24]. -/
def functionalPosPart (Λ : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) : ℝ :=
  sSup (Λ '' {g | ∀ x, 0 ≤ g x ∧ g x ≤ f x})

variable (Λ : C(X, ℝ) →L[ℝ] ℝ)

theorem bddAbove_image_between (f : C(X, ℝ)) :
    BddAbove (Λ '' {g | ∀ x, 0 ≤ g x ∧ g x ≤ f x}) := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine (le_abs_self _).trans ((Λ.le_opNorm g).trans ?_)
  gcongr
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  rw [Real.norm_of_nonneg (hg x).1]
  exact (hg x).2.trans ((le_abs_self _).trans (f.norm_coe_le_norm x))

theorem le_functionalPosPart {f g : C(X, ℝ)} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ f x) :
    Λ g ≤ functionalPosPart Λ f :=
  le_csSup (bddAbove_image_between Λ f) ⟨g, hg, rfl⟩

omit [CompactSpace X] in
theorem functionalPosPart_le {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) {c : ℝ}
    (h : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ f x) → Λ g ≤ c) : functionalPosPart Λ f ≤ c :=
  csSup_le ⟨Λ 0, 0, fun x => ⟨le_rfl, hf x⟩, rfl⟩ (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)

theorem functionalPosPart_nonneg {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ functionalPosPart Λ f := by
  simpa using le_functionalPosPart Λ (f := f) (g := 0) fun x => ⟨le_rfl, hf x⟩

theorem functionalPosPart_add {f₁ f₂ : C(X, ℝ)} (h₁ : ∀ x, 0 ≤ f₁ x) (h₂ : ∀ x, 0 ≤ f₂ x) :
    functionalPosPart Λ (f₁ + f₂) = functionalPosPart Λ f₁ + functionalPosPart Λ f₂ := by
  refine le_antisymm (functionalPosPart_le Λ (fun x => add_nonneg (h₁ x) (h₂ x))
    fun g hg => ?_) ?_
  · have hsplit : g = g ⊓ f₁ + (g - g ⊓ f₁) := by abel
    rw [hsplit, map_add]
    refine add_le_add (le_functionalPosPart Λ fun x => ?_) (le_functionalPosPart Λ fun x => ?_)
    · simp only [ContinuousMap.inf_apply]
      exact ⟨le_min (hg x).1 (h₁ x), min_le_right _ _⟩
    · have hx := (hg x).2
      have h2x := h₂ x
      simp only [ContinuousMap.add_apply] at hx
      simp only [ContinuousMap.sub_apply, ContinuousMap.inf_apply]
      rcases min_choice (g x) (f₁ x) with h | h <;> rw [h] <;> constructor <;>
        linarith [min_le_left (g x) (f₁ x)]
  · rw [← le_sub_iff_add_le]
    refine functionalPosPart_le Λ h₁ fun g₁ hg₁ => ?_
    rw [le_sub_comm]
    refine functionalPosPart_le Λ h₂ fun g₂ hg₂ => ?_
    rw [le_sub_iff_add_le', ← map_add]
    refine le_functionalPosPart Λ fun x => ?_
    simp only [ContinuousMap.add_apply]
    exact ⟨add_nonneg (hg₁ x).1 (hg₂ x).1, add_le_add (hg₁ x).2 (hg₂ x).2⟩

theorem functionalPosPart_smul {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) :
    functionalPosPart Λ (c • f) = c * functionalPosPart Λ f := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, zero_mul]
    refine le_antisymm (functionalPosPart_le Λ (fun _ => le_rfl) fun g hg => ?_)
      (functionalPosPart_nonneg Λ fun _ => le_rfl)
    have : g = 0 := ContinuousMap.ext fun x => le_antisymm (hg x).2 (hg x).1
    rw [this, map_zero]
  · refine le_antisymm (functionalPosPart_le Λ (fun x => ?_) fun g hg => ?_) ?_
    · simpa using mul_nonneg hc.le (hf x)
    · have hg' : ∀ x, 0 ≤ (c⁻¹ • g) x ∧ (c⁻¹ • g) x ≤ f x := by
        intro x
        have hx := hg x
        simp only [ContinuousMap.smul_apply, smul_eq_mul] at hx ⊢
        rw [inv_mul_le_iff₀ hc]
        exact ⟨mul_nonneg (inv_nonneg.mpr hc.le) hx.1, hx.2⟩
      calc Λ g = c * Λ (c⁻¹ • g) := by
            rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        _ ≤ c * functionalPosPart Λ f := by gcongr; exact le_functionalPosPart Λ hg'
    · rw [← le_div_iff₀' hc]
      refine functionalPosPart_le Λ hf fun g hg => ?_
      rw [le_div_iff₀' hc, ← smul_eq_mul, ← map_smul]
      refine le_functionalPosPart Λ fun x => ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hc.le (hg x).1, mul_le_mul_of_nonneg_left (hg x).2 hc.le⟩

omit [CompactSpace X] in
theorem toContinuousMap_toReal_add (f g : C_c(X, ℝ≥0)) :
    (f + g).toReal.toContinuousMap = f.toReal.toContinuousMap + g.toReal.toContinuousMap := by
  ext x
  simp

omit [CompactSpace X] in
theorem toContinuousMap_toReal_smul (c : ℝ≥0) (f : C_c(X, ℝ≥0)) :
    (c • f).toReal.toContinuousMap = (c : ℝ) • f.toReal.toContinuousMap := by
  ext x
  simp [NNReal.smul_def]

/-- The positive part `Λ⁺` as an `ℝ≥0`-linear functional on `C_c(X, ℝ≥0) = C(X, ℝ≥0)`. -/
def functionalPosPartLinear : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := ⟨functionalPosPart Λ f.toReal.toContinuousMap,
    functionalPosPart_nonneg Λ fun x => by simp⟩
  map_add' f g := by
    apply NNReal.eq
    change functionalPosPart Λ (f + g).toReal.toContinuousMap =
      functionalPosPart Λ f.toReal.toContinuousMap + functionalPosPart Λ g.toReal.toContinuousMap
    rw [toContinuousMap_toReal_add]
    exact functionalPosPart_add Λ (fun x => by simp) (fun x => by simp)
  map_smul' c f := by
    apply NNReal.eq
    change functionalPosPart Λ (c • f).toReal.toContinuousMap =
      c * functionalPosPart Λ f.toReal.toContinuousMap
    rw [toContinuousMap_toReal_smul]
    exact functionalPosPart_smul Λ (fun x => by simp) c.2

/-- The negative part `Λ⁻ = Λ⁺ − Λ` as an `ℝ≥0`-linear functional on `C_c(X, ℝ≥0)`. -/
def functionalNegPartLinear : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := ⟨functionalPosPart Λ f.toReal.toContinuousMap - Λ f.toReal.toContinuousMap,
    sub_nonneg.mpr (le_functionalPosPart Λ fun x => ⟨by simp, le_rfl⟩)⟩
  map_add' f g := by
    apply NNReal.eq
    change functionalPosPart Λ (f + g).toReal.toContinuousMap -
        Λ (f + g).toReal.toContinuousMap =
      (functionalPosPart Λ f.toReal.toContinuousMap - Λ f.toReal.toContinuousMap) +
        (functionalPosPart Λ g.toReal.toContinuousMap - Λ g.toReal.toContinuousMap)
    rw [toContinuousMap_toReal_add, map_add,
      functionalPosPart_add Λ (fun x => by simp) (fun x => by simp)]
    ring
  map_smul' c f := by
    apply NNReal.eq
    change functionalPosPart Λ (c • f).toReal.toContinuousMap -
        Λ (c • f).toReal.toContinuousMap =
      c * (functionalPosPart Λ f.toReal.toContinuousMap - Λ f.toReal.toContinuousMap)
    have h : functionalPosPart Λ ((c : ℝ) • f.toReal.toContinuousMap) =
        c * functionalPosPart Λ f.toReal.toContinuousMap :=
      functionalPosPart_smul Λ (fun x => by simp) c.2
    rw [toContinuousMap_toReal_smul, map_smul, h, smul_eq_mul]
    ring

theorem functionalPosPartLinear_apply (f : C_c(X, ℝ≥0)) :
    (functionalPosPartLinear Λ f : ℝ) = functionalPosPart Λ f.toReal.toContinuousMap :=
  rfl

theorem functionalNegPartLinear_apply (f : C_c(X, ℝ≥0)) :
    (functionalNegPartLinear Λ f : ℝ) =
      functionalPosPart Λ f.toReal.toContinuousMap - Λ f.toReal.toContinuousMap :=
  rfl

end Real

section Measure

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

/-- The measure of a positive functional on `C(X, ℝ≥0)` is finite on a compact space. -/
theorem isFiniteMeasure_nnrealRieszMeasure (Λ : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0) :
    IsFiniteMeasure (NNRealRMK.rieszMeasure Λ) := by
  constructor
  let o : C_c(X, ℝ≥0) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have h := NNRealRMK.lintegral_rieszMeasure Λ o
  have ho : ∀ x, (o x : ℝ≥0∞) = 1 := fun x => by
    simp only [show o x = 1 from rfl, ENNReal.coe_one]
  simp_rw [ho, lintegral_one] at h
  rw [h]
  exact ENNReal.coe_lt_top

/-- A continuous function on a compact space as a compactly supported one. -/
def compactlySupportedOfCompact (f : C(X, ℝ)) : C_c(X, ℝ) :=
  ⟨f, HasCompactSupport.of_compactSpace f⟩

/-- **The Riesz representation of a bounded real functional by two finite regular measures**, the
classical result of [BDS82, 3.3, p. 24]: `Λ f = ∫ f dμ⁺ − ∫ f dμ⁻` on a compact Hausdorff space. -/
theorem exists_measure_sub_measure (Λ : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ.Regular ∧ ν.Regular ∧
      ∀ f : C(X, ℝ), Λ f = ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
  refine ⟨NNRealRMK.rieszMeasure (functionalPosPartLinear Λ),
    NNRealRMK.rieszMeasure (functionalNegPartLinear Λ),
    isFiniteMeasure_nnrealRieszMeasure _, isFiniteMeasure_nnrealRieszMeasure _,
    inferInstance, inferInstance, fun f => ?_⟩
  have := isFiniteMeasure_nnrealRieszMeasure (functionalPosPartLinear Λ)
  have := isFiniteMeasure_nnrealRieszMeasure (functionalNegPartLinear Λ)
  set fc := compactlySupportedOfCompact f
  have hsplit : f = (fc.nnrealPart.toReal).toContinuousMap -
      ((-fc).nnrealPart.toReal).toContinuousMap := by
    ext x
    simp [fc, compactlySupportedOfCompact]
  have hint : ∀ (μ : Measure X) [IsFiniteMeasure μ], ∫ x, f x ∂μ =
      ∫ x, (fc.nnrealPart x : ℝ) ∂μ - ∫ x, ((-fc).nnrealPart x : ℝ) ∂μ := by
    intro μ _
    rw [← integral_sub]
    · congr 1
      ext x
      simp [fc, compactlySupportedOfCompact]
    all_goals
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
  simp only [hint, NNRealRMK.integral_rieszMeasure, functionalPosPartLinear_apply,
    functionalNegPartLinear_apply]
  conv_lhs => rw [hsplit, map_sub]
  ring

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
/-- `∫ᵛ f d(μ − ν) = ∫ f dμ − ∫ f dν` for finite measures and `f` integrable for both. -/
theorem integral_toSignedMeasure_sub (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ᵛ x, f x ∂<•(μ.toSignedMeasure - ν.toSignedMeasure) = ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hμ
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hν

omit [T2Space X] in
theorem continuousMap_integrable (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem integrable_toSignedMeasure_sub (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν) :
    (μ.toSignedMeasure - ν.toSignedMeasure).Integrable f := by
  refine VectorMeasure.Integrable.sub_vectorMeasure ?_ ?_
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hμ
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hν

/-- **The Riesz representation of a bounded real functional by a signed measure** [BDS82, 3.3,
p. 24]: `Λ f = ∫ f dμ` for a real (signed, finite) measure `μ`, every continuous `f` being
`μ`-integrable. -/
theorem exists_signedMeasure_eq_integral (Λ : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ s : SignedMeasure X, ∀ f : C(X, ℝ), s.Integrable f ∧ Λ f = ∫ᵛ x, f x ∂<•s := by
  obtain ⟨μ, ν, hμ, hν, -, -, h⟩ := exists_measure_sub_measure Λ
  refine ⟨μ.toSignedMeasure - ν.toSignedMeasure, fun f => ⟨?_, ?_⟩⟩
  · exact integrable_toSignedMeasure_sub μ ν (continuousMap_integrable μ f)
      (continuousMap_integrable ν f)
  · rw [h f, integral_toSignedMeasure_sub μ ν (continuousMap_integrable μ f)
      (continuousMap_integrable ν f)]

omit [T2Space X] in
/-- A signed measure on a compact space integrates every continuous function. -/
theorem signedMeasure_integrable_and_integral_eq (s : SignedMeasure X) (f : C(X, ℝ)) :
    s.Integrable f ∧ ∫ᵛ x, f x ∂<•s = ∫ x, f x ∂s.toJordanDecomposition.posPart -
      ∫ x, f x ∂s.toJordanDecomposition.negPart := by
  have hs := s.toSignedMeasure_toJordanDecomposition
  rw [JordanDecomposition.toSignedMeasure] at hs
  constructor
  · rw [← hs]
    exact integrable_toSignedMeasure_sub _ _ (continuousMap_integrable _ f)
      (continuousMap_integrable _ f)
  · conv_lhs => rw [← hs]
    exact integral_toSignedMeasure_sub _ _ (continuousMap_integrable _ f)
      (continuousMap_integrable _ f)

omit [CompactSpace X] [T2Space X] in
/-- **Uniqueness**: on a compact metrizable space a signed measure is determined by the integrals
of the continuous functions. -/
theorem signedMeasure_ext_of_integral_eq [CompactSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {s t : SignedMeasure X}
    (h : ∀ f : C(X, ℝ), ∫ᵛ x, f x ∂<•s = ∫ᵛ x, f x ∂<•t) : s = t := by
  set Ps := s.toJordanDecomposition.posPart
  set Ns := s.toJordanDecomposition.negPart
  set Pt := t.toJordanDecomposition.posPart
  set Nt := t.toJordanDecomposition.negPart
  have hmeas : Ps + Nt = Pt + Ns := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have hg := h g.toContinuousMap
    rw [(signedMeasure_integrable_and_integral_eq s _).2,
      (signedMeasure_integrable_and_integral_eq t _).2] at hg
    have hi : ∀ (μ : Measure X) [IsFiniteMeasure μ], Integrable (fun x => g x) μ :=
      fun μ _ => continuousMap_integrable μ g.toContinuousMap
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    change ∫ x, g x ∂Ps - ∫ x, g x ∂Ns = ∫ x, g x ∂Pt - ∫ x, g x ∂Nt at hg
    linarith
  have hs := s.toSignedMeasure_toJordanDecomposition
  have ht := t.toSignedMeasure_toJordanDecomposition
  rw [JordanDecomposition.toSignedMeasure] at hs ht
  have hsm := Measure.toSignedMeasure_congr hmeas
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hsm
  rw [← hs, ← ht]
  change Ps.toSignedMeasure - Ns.toSignedMeasure = Pt.toSignedMeasure - Nt.toSignedMeasure
  rw [sub_eq_sub_iff_add_eq_add, hsm]

end Measure


/-! ### `C⁰(K;A)` and its bounded left-linear functionals [BDS82, 3.1, 3.3] -/

section Clifford

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- `(L y)_A = ∑_D (L e_D)_A y_D` for a real-linear `L`. -/
theorem euclideanCliffordBasis_repr_linearMap_apply
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (y : EuclideanCliffordAlgebra n) (A : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr (L y) A =
      ∑ D, (euclideanCliffordBasis n).repr (L (euclideanCliffordBasis n D)) A *
        (euclideanCliffordBasis n).repr y D := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr y]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

omit [TopologicalSpace X] in
variable (n X) in
/-- **`C⁰(K;A)`** [BDS82, 3.1, p. 23]: the `A`-valued functions on `X` whose components `f_A` are
continuous, `C⁰(K;A) = ∏_A C⁰(K;ℝ)`, a left `A`-module under `(a f)(x) = a f(x)`. -/
def cliffordContinuousFunctions :
    Submodule (EuclideanCliffordAlgebra n) (X → EuclideanCliffordAlgebra n) where
  carrier := {f | ∀ A, Continuous fun x => (euclideanCliffordBasis n).repr (f x) A}
  add_mem' {f g} hf hg A := by
    simp only [Pi.add_apply, map_add, Finsupp.add_apply]
    exact (hf A).add (hg A)
  zero_mem' A := by
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero]
    exact continuous_const
  smul_mem' a f hf A := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (continuous_finsetSum _ fun D _ => continuous_const.mul (hf D)).congr fun x =>
      (euclideanCliffordBasis_repr_linearMap_apply (LinearMap.mulLeft ℝ a) _ A).symm

/-- The component `f_A ∈ C⁰(K;ℝ)` of `f ∈ C⁰(K;A)`. -/
def cliffordComponent (f : cliffordContinuousFunctions n X) (A : Finset (Fin n)) : C(X, ℝ) :=
  ⟨fun x => (euclideanCliffordBasis n).repr ((f : X → EuclideanCliffordAlgebra n) x) A, f.2 A⟩

/-- A real function `g` as the `A`-valued function `g e_∅`. -/
def scalarCliffordFunction (g : C(X, ℝ)) : cliffordContinuousFunctions n X :=
  ⟨fun x => g x • (1 : EuclideanCliffordAlgebra n), fun A => by
    simp only [map_smul, euclideanCliffordBasis_repr_one_eq_single, Finsupp.smul_apply,
      smul_eq_mul]
    exact g.continuous.mul continuous_const⟩

theorem coe_scalarCliffordFunction (g : C(X, ℝ)) :
    ((scalarCliffordFunction g : cliffordContinuousFunctions n X) :
      X → EuclideanCliffordAlgebra n) = fun x => g x • (1 : EuclideanCliffordAlgebra n) :=
  rfl

/-- `f = ∑_A e_A f_A` in `C⁰(K;A)` [BDS82, 3.1, p. 23]. -/
theorem eq_sum_smul_scalarCliffordFunction (f : cliffordContinuousFunctions n X) :
    f = ∑ A, euclideanCliffordBasis n A • scalarCliffordFunction (cliffordComponent f A) := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr ((f : X → EuclideanCliffordAlgebra n) x)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Submodule.coe_smul, Pi.smul_apply, coe_scalarCliffordFunction, smul_eq_mul,
    mul_smul_comm, mul_one]
  rfl

/-- `g ↦ g e_∅` is real-linear. -/
def scalarCliffordLinear : C(X, ℝ) →ₗ[ℝ] cliffordContinuousFunctions n X where
  toFun := scalarCliffordFunction
  map_add' g h := by
    apply Subtype.ext
    funext x
    simp [coe_scalarCliffordFunction, add_smul]
  map_smul' c g := by
    apply Subtype.ext
    funext x
    simp [coe_scalarCliffordFunction, mul_smul]

/-- `|a_A| ≤ |a|₀`. -/
theorem abs_repr_le_sqrt_cliffordInnerZero (a : EuclideanCliffordAlgebra n) (A : Finset (Fin n)) :
    |(euclideanCliffordBasis n).repr a A| ≤ Real.sqrt (cliffordInnerZero n a a) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc ((euclideanCliffordBasis n).repr a A) ^ 2
      ≤ 2 ^ n * ((euclideanCliffordBasis n).repr a A) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two)
    _ ≤ _ := two_pow_mul_repr_sq_le_cliffordInnerZero a A

/-- `|r e_∅|₀² = 2ⁿ r²`. -/
theorem cliffordInnerZero_smul_one (r : ℝ) :
    cliffordInnerZero n (r • (1 : EuclideanCliffordAlgebra n)) (r • 1) = 2 ^ n * r ^ 2 := by
  rw [cliffordInnerZero_self, map_smul, euclideanCliffordBasis_repr_one_eq_single]
  congr 1
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro B _ hB
    simp [Ne.symm hB]
  · simp

/-- `‖g e_∅‖ ≤ 2^{n/2} ‖g‖` for the norm of [BDS82, 3.1, p. 23]. -/
theorem cliffordSupNorm_scalarCliffordFunction_le (g : C(X, ℝ)) [CompactSpace X] :
    cliffordSupNorm Set.univ
        ((scalarCliffordFunction g : cliffordContinuousFunctions n X) :
          X → EuclideanCliffordAlgebra n) ≤
      ENNReal.ofReal (Real.sqrt (2 ^ n) * ‖g‖) := by
  refine iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal ?_
  rw [coe_scalarCliffordFunction, cliffordInnerZero_smul_one, Real.sqrt_mul (by positivity),
    Real.sqrt_sq_eq_abs]
  exact mul_le_mul_of_nonneg_left (by simpa using g.norm_coe_le_norm x) (Real.sqrt_nonneg _)

variable (n X) in
/-- A left `A`-linear functional on `C⁰(K;A)` is **bounded** [BDS82, 2.6, p. 15; 3.1, p. 23]:
`|⟨T, f⟩|₀ ≤ C ‖f‖`, `‖f‖ = sup_K |f(x)|₀`. -/
def IsBoundedCliffordContinuousFunctional
    (T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n) : Prop :=
  ∃ C : ℝ≥0, ∀ f : cliffordContinuousFunctions n X,
    ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
      C * cliffordSupNorm Set.univ (f : X → EuclideanCliffordAlgebra n)

/-- The real functional `τ_B(g) = ⟨T, g e_∅⟩_B` of a left-linear `T` on `C⁰(K;A)`. -/
def cliffordComponentFunctional
    (T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (B : Finset (Fin n)) : C(X, ℝ) →ₗ[ℝ] ℝ :=
  ((euclideanCliffordBasis n).coord B).comp ((T.restrictScalars ℝ).comp scalarCliffordLinear)

theorem cliffordComponentFunctional_apply
    (T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (B : Finset (Fin n)) (g : C(X, ℝ)) :
    cliffordComponentFunctional T B g =
      (euclideanCliffordBasis n).repr (T (scalarCliffordFunction g)) B :=
  rfl

/-- **The components of a bounded `T` are bounded real functionals** on `C⁰(K;ℝ)`:
`|τ_B(g)| ≤ 2^{n/2} C ‖g‖`. -/
theorem abs_cliffordComponentFunctional_le [CompactSpace X]
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n}
    {C : ℝ≥0}
    (hC : ∀ f : cliffordContinuousFunctions n X,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C * cliffordSupNorm Set.univ (f : X → EuclideanCliffordAlgebra n))
    (B : Finset (Fin n)) (g : C(X, ℝ)) :
    ‖cliffordComponentFunctional T B g‖ ≤ (C * Real.sqrt (2 ^ n)) * ‖g‖ := by
  rw [cliffordComponentFunctional_apply, Real.norm_eq_abs]
  refine (abs_repr_le_sqrt_cliffordInnerZero _ B).trans ?_
  have h : ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T (scalarCliffordFunction g))
      (T (scalarCliffordFunction g)))) ≤ C * ENNReal.ofReal (Real.sqrt (2 ^ n) * ‖g‖) :=
    (hC (scalarCliffordFunction g)).trans
      (by gcongr; exact cliffordSupNorm_scalarCliffordFunction_le g)
  rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← mul_assoc,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

variable [MeasurableSpace X]

omit [TopologicalSpace X] in
/-- `∫ g e_∅ dμ = ∑_B (∫ g dμ_B) e_B` [BDS82, 3.2, p. 24]. -/
theorem cliffordMeasureIntegral_smul_one (μ : Finset (Fin n) → SignedMeasure X) (g : X → ℝ) :
    cliffordMeasureIntegral μ (fun x => g x • (1 : EuclideanCliffordAlgebra n)) =
      ∑ B, (∫ᵛ x, g x ∂<•(μ B)) • euclideanCliffordBasis n B := by
  rw [cliffordMeasureIntegral, Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp [euclideanCliffordBasis_repr_one_eq_single]
  · intro A _ hA
    simp [euclideanCliffordBasis_repr_one_eq_single, Ne.symm hA]
  · simp

/-- **The Riesz representation theorem** [BDS82, 3.3, Theorem, p. 24]: a bounded left
`A`-linear functional `T` on `C⁰(K;A)` is `⟨T, f⟩ = ∫ f dμ` for an `A`-valued measure `μ`, every
`f ∈ C⁰(K;A)` being `μ`-integrable. -/
theorem exists_cliffordMeasureIntegral_eq [CompactSpace X] [T2Space X] [BorelSpace X]
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n}
    (hT : IsBoundedCliffordContinuousFunctional n X T) :
    ∃ μ : Finset (Fin n) → SignedMeasure X, ∀ f : cliffordContinuousFunctions n X,
      CliffordIntegrable μ f ∧ T f = cliffordMeasureIntegral μ f := by
  obtain ⟨C, hC⟩ := hT
  choose μ hμ using fun B => exists_signedMeasure_eq_integral
    ((cliffordComponentFunctional T B).mkContinuous _ (abs_cliffordComponentFunctional_le hC B))
  refine ⟨μ, fun f => ⟨fun A B => (hμ B (cliffordComponent f A)).1, ?_⟩⟩
  conv_lhs => rw [eq_sum_smul_scalarCliffordFunction f]
  rw [map_sum, cliffordMeasureIntegral]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_smul, smul_eq_mul]
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr
    (T (scalarCliffordFunction (cliffordComponent f A)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mul_smul_comm]
  congr 1
  exact (hμ B (cliffordComponent f A)).2

/-- **Uniqueness of the `A`-valued measure** [BDS82, 3.3, Theorem, p. 24]: on a compact
metrizable space, `μ` is determined by the integrals `∫ f dμ`, `f ∈ C⁰(K;A)`. -/
theorem cliffordMeasure_eq_of_cliffordMeasureIntegral_eq [CompactSpace X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {μ ν : Finset (Fin n) → SignedMeasure X}
    (h : ∀ f : cliffordContinuousFunctions n X,
      cliffordMeasureIntegral μ f = cliffordMeasureIntegral ν f) :
    μ = ν := by
  funext B
  refine signedMeasure_ext_of_integral_eq fun g => ?_
  have hg := h (scalarCliffordFunction g)
  rw [coe_scalarCliffordFunction, cliffordMeasureIntegral_smul_one,
    cliffordMeasureIntegral_smul_one] at hg
  have hB := congrArg (fun a => (euclideanCliffordBasis n).repr a B) hg
  simpa [map_sum, Finsupp.single_apply] using hB

/-- **The Riesz representation theorem with uniqueness** [BDS82, 3.3, Theorem, p. 24]: on a
compact metrizable space every bounded left `A`-linear functional on `C⁰(K;A)` is
`⟨T, f⟩ = ∫ f dμ` for exactly one `A`-valued measure `μ`. -/
theorem existsUnique_cliffordMeasureIntegral_eq [CompactSpace X] [T2Space X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X]
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n}
    (hT : IsBoundedCliffordContinuousFunctional n X T) :
    ∃! μ : Finset (Fin n) → SignedMeasure X, ∀ f : cliffordContinuousFunctions n X,
      T f = cliffordMeasureIntegral μ f := by
  obtain ⟨μ, hμ⟩ := exists_cliffordMeasureIntegral_eq hT
  exact ⟨μ, fun f => (hμ f).2, fun ν hν =>
    cliffordMeasure_eq_of_cliffordMeasureIntegral_eq fun f => ((hν f).symm.trans (hμ f).2)⟩

end Clifford

/-! ### Functionals bounded by `p_K` [BDS82, 3.4] -/

section Restrict

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- The restriction `C⁰(X;A) → C⁰(K;A)`, `f ↦ f|_K`. -/
def cliffordRestrict (K : Set X) :
    cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      cliffordContinuousFunctions n K where
  toFun f := ⟨fun x : K => (f : X → EuclideanCliffordAlgebra n) x,
    fun A => (f.2 A).comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_cliffordRestrict (K : Set X) (f : cliffordContinuousFunctions n X) :
    ((cliffordRestrict K f : cliffordContinuousFunctions n K) : K → EuclideanCliffordAlgebra n) =
      fun x : K => (f : X → EuclideanCliffordAlgebra n) x :=
  rfl

/-- **Every `g ∈ C⁰(K;A)` is the restriction of some `f ∈ C⁰(X;A)`** for a closed `K` in a normal
space (Tietze, componentwise). -/
theorem cliffordRestrict_surjective [NormalSpace X] {K : Set X} (hK : IsClosed K) :
    Function.Surjective (cliffordRestrict (n := n) K) := by
  intro g
  choose G hG using fun A => ContinuousMap.exists_restrict_eq hK (cliffordComponent g A)
  refine ⟨∑ A, euclideanCliffordBasis n A • scalarCliffordFunction (G A), ?_⟩
  conv_rhs => rw [eq_sum_smul_scalarCliffordFunction g]
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_smul, ← hG A]
  rfl

/-- `p_K(f) = ‖f|_K‖`: the seminorm `p_K` of [BDS82, 3.4, p. 25] is the norm of the restriction. -/
theorem cliffordSupNorm_cliffordRestrict (K : Set X) (f : cliffordContinuousFunctions n X) :
    cliffordSupNorm Set.univ
        ((cliffordRestrict K f : cliffordContinuousFunctions n K) :
          K → EuclideanCliffordAlgebra n) =
      cliffordSupNorm K (f : X → EuclideanCliffordAlgebra n) := by
  refine le_antisymm (iSup₂_le fun x _ => ?_) (iSup₂_le fun x hx => ?_)
  · exact le_iSup₂ (f := fun y (_ : y ∈ K) => ENNReal.ofReal (Real.sqrt (cliffordInnerZero n
      ((f : X → EuclideanCliffordAlgebra n) y) ((f : X → EuclideanCliffordAlgebra n) y))))
      x.1 x.2
  · exact le_iSup₂ (f := fun (y : K) (_ : y ∈ Set.univ) => ENNReal.ofReal (Real.sqrt
      (cliffordInnerZero n ((f : X → EuclideanCliffordAlgebra n) y)
        ((f : X → EuclideanCliffordAlgebra n) y)))) ⟨x, hx⟩ (Set.mem_univ _)

/-- A functional bounded by `C p_K` only depends on `f|_K`. -/
theorem eq_of_cliffordRestrict_eq {K : Set X}
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n} {C : ℝ≥0}
    (hC : ∀ f : cliffordContinuousFunctions n X,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C * cliffordSupNorm K (f : X → EuclideanCliffordAlgebra n))
    {f g : cliffordContinuousFunctions n X} (hfg : cliffordRestrict K f = cliffordRestrict K g) :
    T f = T g := by
  have h0 : cliffordSupNorm K ((f - g : cliffordContinuousFunctions n X) :
      X → EuclideanCliffordAlgebra n) = 0 := by
    rw [← cliffordSupNorm_cliffordRestrict, map_sub, hfg, sub_self]
    refine le_antisymm (iSup₂_le fun x _ => ?_) bot_le
    simp [cliffordInnerZero_self]
  have h := hC (f - g)
  rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  have hz : cliffordNormZero n (T (f - g)) = 0 := le_antisymm h (Real.sqrt_nonneg _)
  rwa [cliffordNormZero_eq_zero_iff, map_sub, sub_eq_zero] at hz

/-- The functional induced on `C⁰(K;A)` by a functional bounded by `C p_K`. -/
def cliffordRestrictFunctional [NormalSpace X] {K : Set X} (hK : IsClosed K)
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n} {C : ℝ≥0}
    (hC : ∀ f : cliffordContinuousFunctions n X,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C * cliffordSupNorm K (f : X → EuclideanCliffordAlgebra n)) :
    cliffordContinuousFunctions n K →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun g := T (Function.surjInv (cliffordRestrict_surjective hK) g)
  map_add' g h := by
    rw [← map_add]
    refine eq_of_cliffordRestrict_eq hC ?_
    have hs := cliffordRestrict_surjective (n := n) hK
    rw [map_add, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]
  map_smul' a g := by
    rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]
    refine eq_of_cliffordRestrict_eq hC ?_
    have hs := cliffordRestrict_surjective (n := n) hK
    rw [map_smul, Function.surjInv_eq hs, Function.surjInv_eq hs]

theorem cliffordRestrictFunctional_cliffordRestrict [NormalSpace X] {K : Set X}
    (hK : IsClosed K)
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n} {C : ℝ≥0}
    (hC : ∀ f : cliffordContinuousFunctions n X,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C * cliffordSupNorm K (f : X → EuclideanCliffordAlgebra n))
    (f : cliffordContinuousFunctions n X) :
    cliffordRestrictFunctional hK hC (cliffordRestrict K f) = T f :=
  eq_of_cliffordRestrict_eq hC (Function.surjInv_eq _ _)

theorem isBounded_cliffordRestrictFunctional [NormalSpace X] {K : Set X} (hK : IsClosed K)
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n} {C : ℝ≥0}
    (hC : ∀ f : cliffordContinuousFunctions n X,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C * cliffordSupNorm K (f : X → EuclideanCliffordAlgebra n)) :
    IsBoundedCliffordContinuousFunctional n K (cliffordRestrictFunctional hK hC) := by
  refine ⟨C, fun g => ?_⟩
  obtain ⟨f, rfl⟩ := cliffordRestrict_surjective hK g
  rw [cliffordRestrictFunctional_cliffordRestrict, cliffordSupNorm_cliffordRestrict]
  exact hC f

/-- **A functional bounded by `C p_K` is an `A`-valued measure on `K`** [BDS82, 3.4, p. 25]: if
`|⟨T, f⟩|₀ ≤ C p_K(f)` on `C⁰(X;A)` for a compact `K` in a normal Hausdorff space, then
`⟨T, f⟩ = ∫_K f dμ` for an `A`-valued measure `μ` on `K`. With `X = Ω` and `K = K_s`
(`exists_exhaustionSet_bound`) this is the representation of `T ∈ C⁰*(Ω;A)` of the source. -/
theorem exists_cliffordMeasureIntegral_restrict_eq [T2Space X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K)
    {T : cliffordContinuousFunctions n X →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n} {C : ℝ≥0}
    (hC : ∀ f : cliffordContinuousFunctions n X,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C * cliffordSupNorm K (f : X → EuclideanCliffordAlgebra n)) :
    ∃ μ : Finset (Fin n) → SignedMeasure K, ∀ f : cliffordContinuousFunctions n X,
      T f = cliffordMeasureIntegral μ fun x : K => (f : X → EuclideanCliffordAlgebra n) x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨μ, hμ⟩ := exists_cliffordMeasureIntegral_eq
    (isBounded_cliffordRestrictFunctional hK.isClosed hC)
  refine ⟨μ, fun f => ?_⟩
  rw [← cliffordRestrictFunctional_cliffordRestrict hK.isClosed hC f, (hμ _).2]
  rfl

end Restrict

end CliffordAnalysis
