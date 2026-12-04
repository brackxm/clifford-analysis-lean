/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.DistributionalDirac
public import ClassicalAnalysis.DistributionTheory.EuclideanOpens
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Maps of the values, finite sums and iterated derivatives of distributions

Bookkeeping for distributions on all of a finite-dimensional space `E`, with values in a normed
space:

* `Distribution.mapCLM` of a composite, a sum and a multiple of continuous linear maps of the values
  (`mapCLM_mapCLM`, `mapCLM_add_left`, `mapCLM_sum_left`, `mapCLM_smul_left`), its commutation with
  the line derivatives (`mapCLM_lineDerivCLM`) and its value on a locally integrable function
  (`mapCLM_ofFun_euclidean`); the distribution of a finite sum of locally integrable functions
  (`ofFun_finsetSum`) and the value of a finite sum of test functions (`testFunction_finsetSum_apply`);
* the derivative `∂_{v₁} ⋯ ∂_{v_j}` along a list of directions, of test functions (`testIterDeriv`)
  and of distributions (`distIterDeriv`), with `⟨∂_{v₁} ⋯ ∂_{v_j} T, φ⟩ = (−1)ʲ ⟨T, ∂_{v₁} ⋯ ∂_{v_j} φ⟩`
  (`distIterDeriv_apply`), and the list of directions of a multi-index (`multiIndexDirections`);
* **the distributional derivative of a `C¹` function is its derivative**
  (`lineDerivCLM_ofFun`): `∂_v g = (x ↦ Dg(x) v)` as distributions, by integration by parts
  ([Sch66, II §1, (II, 1; 4), p. 35]).

Moved here on 2026-12-03 (decision D26) from
`CliffordAnalysis/FunctionTheory/Polymonogenic/PolymonogenicADistribution.lean`, which uses them for
the `A`-distributions of [DB79].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

namespace ClassicalAnalysis

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

theorem mapCLM_mapCLM {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (A : F₂ →L[ℝ] F₃) (A' : F₁ →L[ℝ] F₂) (T : 𝓓'(Ω, F₁)) :
    Distribution.mapCLM A (Distribution.mapCLM A' T) = Distribution.mapCLM (A ∘L A') T := rfl

theorem mapCLM_add_left {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (A A' : F₁ →L[ℝ] F₂) (T : 𝓓'(Ω, F₁)) :
    Distribution.mapCLM (A + A') T = Distribution.mapCLM A T + Distribution.mapCLM A' T := rfl

theorem mapCLM_sum_left {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {ι : Type*} (s : Finset ι) (A : ι → F₁ →L[ℝ] F₂)
    (T : 𝓓'(Ω, F₁)) :
    Distribution.mapCLM (∑ i ∈ s, A i) T = ∑ i ∈ s, Distribution.mapCLM (A i) T := by
  ext φ; simp [sum_apply]

theorem mapCLM_smul_left {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (c : ℝ) (A : F₁ →L[ℝ] F₂) (T : 𝓓'(Ω, F₁)) :
    Distribution.mapCLM (c • A) T = c • Distribution.mapCLM A T := rfl

theorem mapCLM_lineDerivCLM {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (A : F₁ →L[ℝ] F₂) (v : E) (T : 𝓓'(Ω, F₁)) :
    Distribution.mapCLM A (Distribution.lineDerivCLM v T : 𝓓'(Ω, F₁)) =
      (Distribution.lineDerivCLM v (Distribution.mapCLM A T) : 𝓓'(Ω, F₂)) := by
  ext φ; simp [Distribution.lineDerivCLM_apply]

/-- The value of a finite sum of test functions. -/
theorem testFunction_finsetSum_apply {ι : Type*} (s : Finset ι) (f : ι → 𝓓(Ω, ℝ)) (y : E) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

end Maps

section Functions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}

omit [BorelSpace E] in
theorem locallyIntegrable_clm_comp {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (A : F₁ →L[ℝ] F₂) {h : E → F₁}
    (hh : LocallyIntegrable h μ) : LocallyIntegrable (fun x => A (h x)) μ :=
  (hh.smul (‖A‖ : ℝ)).mono (A.continuous.comp_aestronglyMeasurable hh.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg A)]
      exact A.le_opNorm _)

/-- `mapCLM A` of the distribution of `h` is the distribution of `A ∘ h`. -/
theorem mapCLM_ofFun_euclidean {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₁] [CompleteSpace F₂]
    (A : F₁ →L[ℝ] F₂) {h : E → F₁} (hh : LocallyIntegrable h μ) :
    Distribution.mapCLM A (Distribution.ofFun (⊤ : Opens E) h μ ⊤) =
      Distribution.ofFun (⊤ : Opens E) (fun x => A (h x)) μ ⊤ := by
  ext φ : 1
  rw [Distribution.mapCLM_apply, Distribution.ofFun_apply (hh.locallyIntegrableOn _),
    Distribution.ofFun_apply ((locallyIntegrable_clm_comp A hh).locallyIntegrableOn _),
    ← A.integral_comp_comm (φ.integrable_smul (hh.locallyIntegrableOn _))]
  simp_rw [map_smul]

omit [FiniteDimensional ℝ E] in
/-- The distribution of a finite sum of locally integrable functions. -/
theorem ofFun_finsetSum {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {ι : Type*} (s : Finset ι) (h : ι → E → F₁) (hh : ∀ i, LocallyIntegrable (h i) μ) :
    Distribution.ofFun (⊤ : Opens E) (fun x => ∑ i ∈ s, h i x) μ ⊤ =
      ∑ i ∈ s, Distribution.ofFun (⊤ : Opens E) (h i) μ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Distribution.ofFun_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hs : LocallyIntegrable (fun x => ∑ i ∈ s, h i x) μ := by
      simpa using locallyIntegrable_finsetSum s fun i _ => hh i
    rw [← ih, ← Distribution.ofFun_add ((hh a).locallyIntegrableOn _) (hs.locallyIntegrableOn _)]
    rfl

/-- **The distributional derivative of a `C¹` function** is its derivative:
`∂_v g = (x ↦ Dg(x) v)` [Sch66, II §1, (II, 1; 4), p. 35], by integration by parts against the
compactly supported test functions. -/
theorem lineDerivCLM_ofFun [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) (v : E) :
    (Distribution.lineDerivCLM v (Distribution.ofFun (⊤ : Opens E) g μ ⊤) :
        𝓓'((⊤ : Opens E), F)) =
      Distribution.ofFun (⊤ : Opens E) (fun x => fderiv ℝ g x v) μ ⊤ := by
  have hgi : LocallyIntegrableOn g (⊤ : Opens E) μ :=
    (hg.continuous.locallyIntegrable).locallyIntegrableOn _
  have hdc : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdi : LocallyIntegrableOn (fun x => fderiv ℝ g x v) (⊤ : Opens E) μ :=
    hdc.locallyIntegrable.locallyIntegrableOn _
  ext φ : 1
  have hφ : Differentiable ℝ (⇑φ) := φ.contDiff.differentiable (by simp)
  set ψ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ v φ with hψ
  have hψ_apply : ∀ x, ψ x = fderiv ℝ (⇑φ) x v := fun x => by
    rw [hψ, TestFunction.lineDerivCLM_apply_of_le le_top, (hφ x).lineDeriv_eq_fderiv]
  rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hgi, Distribution.ofFun_apply hdi]
  rw [← hψ]
  simp only [hψ_apply]
  refine (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := ⇑φ) (g := g) (v := v) ?_ ?_ ?_ ?_ ?_).symm
  · exact (ψ.integrable_smul hgi).congr (.of_forall fun x => by simp only [hψ_apply])
  · exact φ.integrable_smul hdi
  · exact φ.integrable_smul hgi
  · exact fun x _ => hφ x
  · exact fun x _ => (hg.differentiable one_ne_zero) x

end Functions

section IteratedDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative `∂_{v₁} ⋯ ∂_{v_j}` of a test function along a list of directions. -/
def testIterDeriv (l : List E) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  l.foldr (fun v ψ => TestFunction.lineDerivCLM ℝ v ψ) φ

/-- The derivative `∂_{v₁} ⋯ ∂_{v_j}` of a distribution. -/
def distIterDeriv (l : List E) (T : 𝓓'(Ω, F)) : 𝓓'(Ω, F) :=
  l.foldr (fun v X => (Distribution.lineDerivCLM v X : 𝓓'(Ω, F))) T

theorem lineDerivCLM_testIterDeriv (v : E) (l : List E) (φ : 𝓓(Ω, ℝ)) :
    (TestFunction.lineDerivCLM ℝ v (testIterDeriv l φ) : 𝓓(Ω, ℝ)) =
      testIterDeriv l (TestFunction.lineDerivCLM ℝ v φ) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [testIterDeriv, List.foldr_cons] at ih ⊢
    rw [testFunction_lineDerivCLM_comm, ih]

/-- `⟨∂_{v₁} ⋯ ∂_{v_j} T, φ⟩ = (−1)ʲ ⟨T, ∂_{v₁} ⋯ ∂_{v_j} φ⟩`. -/
theorem distIterDeriv_apply (l : List E) (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    distIterDeriv l T φ = (-1 : ℝ) ^ l.length • T (testIterDeriv l φ) := by
  induction l generalizing φ with
  | nil => simp [distIterDeriv, testIterDeriv]
  | cons v l ih =>
    change (Distribution.lineDerivCLM v (distIterDeriv l T) : 𝓓'(Ω, F)) φ = _
    rw [Distribution.lineDerivCLM_apply, ih, ← lineDerivCLM_testIterDeriv, List.length_cons,
      pow_succ, mul_neg_one, neg_smul]
    rfl

/-- The list of directions of the multi-index `α`: `αᵢ` copies of each `eᵢ`. -/
def multiIndexDirections {m : ℕ} (α : Fin m → ℕ) : List (EuclideanPoint m) :=
  (List.finRange m).flatMap fun i => List.replicate (α i) (standardBasisVector i)

theorem length_multiIndexDirections {m : ℕ} (α : Fin m → ℕ) :
    (multiIndexDirections α).length = ∑ i, α i := by
  rw [multiIndexDirections, List.length_flatMap, Fin.sum_univ_def]
  simp

end IteratedDerivatives

end ClassicalAnalysis
