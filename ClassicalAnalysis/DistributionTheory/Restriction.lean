/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.DistributionalDirac

/-!
# The restriction of a distribution to an open subset

For open sets `Ω₁ ⊆ Ω₂` a test function on `Ω₁` is one on `Ω₂` (mathlib's `TestFunction.monoCLM`,
extension by zero), and a distribution `T` on `Ω₂` restricts to `T|_{Ω₁}(φ) = T(φ)` on `Ω₁`
(`distRestrict`) [Sch66, I §3, p. 26: the distribution "induced" on an open subset]. It commutes
with the derivatives and with the operators `∑ᵢ Mᵢ ∂_{vᵢ}` (`distRestrict_lineDerivCLM`,
`distRestrict_distributionalDiracWith`, and their iterates), and the restriction of a locally
integrable function is the function (`distRestrict_ofFun`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions
open TopologicalSpace MeasureTheory

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω₁ Ω₂ : Opens E}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]
  {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul ℝ G]
  {ι : Type*} [Fintype ι]

/-- **The restriction of a distribution on `Ω₂` to an open `Ω₁ ⊆ Ω₂`**,
`T|_{Ω₁}(φ) = T(φ)`, `φ` extended by zero. -/
def distRestrict (_h : Ω₁ ≤ Ω₂) : 𝓓'(Ω₂, F) →L[ℝ] 𝓓'(Ω₁, F) :=
  (TestFunction.monoCLM ℝ : 𝓓(Ω₁, ℝ) →L[ℝ] 𝓓(Ω₂, ℝ)).precompCompactConvergenceCLM F

theorem distRestrict_apply (h : Ω₁ ≤ Ω₂) (T : 𝓓'(Ω₂, F)) (φ : 𝓓(Ω₁, ℝ)) :
    distRestrict h T φ = T (TestFunction.monoCLM ℝ φ) := rfl

/-- A test function on `Ω₁` as one on `Ω₂ ⊇ Ω₁` is the same function. -/
theorem coe_monoCLM (h : Ω₁ ≤ Ω₂) (φ : 𝓓(Ω₁, ℝ)) :
    ((TestFunction.monoCLM ℝ φ : 𝓓(Ω₂, ℝ)) : E → ℝ) = φ := by
  rw [TestFunction.monoCLM_apply]
  simp [h]

theorem monoCLM_lineDerivCLM (h : Ω₁ ≤ Ω₂) (v : E) (φ : 𝓓(Ω₁, ℝ)) :
    (TestFunction.monoCLM ℝ (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω₁, ℝ)) : 𝓓(Ω₂, ℝ)) =
      TestFunction.lineDerivCLM ℝ v (TestFunction.monoCLM ℝ φ : 𝓓(Ω₂, ℝ)) := by
  ext x
  rw [coe_monoCLM h, TestFunction.lineDerivCLM_apply, TestFunction.lineDerivCLM_apply,
    coe_monoCLM h]

theorem distRestrict_mapCLM (h : Ω₁ ≤ Ω₂) (A : F →L[ℝ] G) (T : 𝓓'(Ω₂, F)) :
    distRestrict h (Distribution.mapCLM A T) = Distribution.mapCLM A (distRestrict h T) := rfl

/-- **The restriction commutes with the derivatives.** -/
theorem distRestrict_lineDerivCLM (h : Ω₁ ≤ Ω₂) (v : E) (T : 𝓓'(Ω₂, F)) :
    distRestrict h (Distribution.lineDerivCLM v T : 𝓓'(Ω₂, F)) =
      (Distribution.lineDerivCLM v (distRestrict h T) : 𝓓'(Ω₁, F)) := by
  ext φ
  rw [distRestrict_apply, Distribution.lineDerivCLM_apply, Distribution.lineDerivCLM_apply,
    distRestrict_apply, monoCLM_lineDerivCLM h]

/-- **The restriction commutes with `∑ᵢ Mᵢ ∂_{vᵢ}`.** -/
theorem distRestrict_distributionalDiracWith (h : Ω₁ ≤ Ω₂) (v : ι → E) (M : ι → F →L[ℝ] G)
    (T : 𝓓'(Ω₂, F)) :
    distRestrict h (distributionalDiracWith (Ω := Ω₂) v M T) =
      distributionalDiracWith (Ω := Ω₁) v M (distRestrict h T) := by
  rw [distributionalDiracWith_eq_sum, distributionalDiracWith_eq_sum, map_sum]
  simp_rw [distRestrict_mapCLM, distRestrict_lineDerivCLM]

theorem distRestrict_distributionalDiracWith_iterate (h : Ω₁ ≤ Ω₂) (v : ι → E)
    (M : ι → F →L[ℝ] F) (j : ℕ) (T : 𝓓'(Ω₂, F)) :
    distRestrict h ((distributionalDiracWith (Ω := Ω₂) v M)^[j] T) =
      (distributionalDiracWith (Ω := Ω₁) v M)^[j] (distRestrict h T) := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      distRestrict_distributionalDiracWith]

/-- **The restriction of a locally integrable function is the function.** -/
theorem distRestrict_ofFun [MeasurableSpace E] [OpensMeasurableSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : Ω₁ ≤ Ω₂) {f : E → F} {μ : Measure E}
    (hf : LocallyIntegrableOn f Ω₂ μ) :
    distRestrict h (Distribution.ofFun Ω₂ f μ ⊤) = Distribution.ofFun Ω₁ f μ ⊤ := by
  ext φ
  rw [distRestrict_apply, Distribution.ofFun_apply hf, Distribution.ofFun_apply
    (hf.mono_set h), coe_monoCLM h]

end ClassicalAnalysis
