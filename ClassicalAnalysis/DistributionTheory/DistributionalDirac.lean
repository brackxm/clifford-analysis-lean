/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.Analysis.Distribution.Distribution
public import ClassicalAnalysis.Calculus.ElementaryAnalysis

/-!
# First-order operators `∑ᵢ Mᵢ ∂_{vᵢ}` on distributions

Every Dirac-type operator of the library on distributions has the form
`T ↦ ∑ᵢ Mᵢ (∂_{vᵢ} T)`: finitely many directions `vᵢ` of the base space and continuous linear
maps `Mᵢ` of the values (left or right multiplication by a Clifford generator, by a metric dual
basis vector, by `i`, `j`, `k`, or the identity for `∂₀`).  This file defines it once,
`distributionalDiracWith v M`, as a continuous linear map `𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, G)` built from
mathlib's `Distribution.mapCLM` and `Distribution.lineDerivCLM` [BDS82, 4.4], with no Clifford
algebra in sight, and proves:

* its value on a test function, `D T φ = ∑ᵢ Mᵢ(−T(∂_{vᵢ} φ))` (`distributionalDiracWith_apply`),
  and its continuity there: `T_k(ψ) → S(ψ)` for every `ψ` gives `(D T_k)(φ) → (D S)(φ)`
  (`tendsto_distributionalDiracWith_apply`);
* the intertwining `W (D_M T) = D_{M'} (A T)` when `W Mᵢ = M'ᵢ A` (`mapCLM_distributionalDiracWith`)
  and its iterates;
* the commutation of two such operators with commuting coefficients
  (`distributionalDiracWith_comm`), from Schwarz's theorem on test functions
  (`testFunction_lineDerivCLM_comm`), and with a line derivative.

The operators of `CliffordAnalysis` read off it: `distributionalDirac`,
`distributionalRightDirac`, `metricDistributionalDirac`, `ckDistributionalDiracWith` (with
`ckDistributionalDirac` and `ckDistributionalRightDirac`), `quaternionDistributionalDiracWith`
and `ckDistributionalSpatialRightDirac`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions BigOperators

open TopologicalSpace Filter Topology

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]
  {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F'] [IsTopologicalAddGroup F']
  [ContinuousSMul ℝ F']
  {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul ℝ G]
  {G' : Type*} [AddCommGroup G'] [Module ℝ G'] [TopologicalSpace G'] [IsTopologicalAddGroup G']
  [ContinuousSMul ℝ G']
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Line derivatives of test functions commute** (Schwarz). -/
theorem testFunction_lineDerivCLM_comm (v w : E) (φ : 𝓓(Ω, ℝ)) :
    (TestFunction.lineDerivCLM ℝ v (TestFunction.lineDerivCLM ℝ w φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) =
      (TestFunction.lineDerivCLM ℝ w (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) :
        𝓓(Ω, ℝ)) := by
  have h1 : ∀ (u : E) (ψ : 𝓓(Ω, ℝ)),
      ((TestFunction.lineDerivCLM ℝ u ψ : 𝓓(Ω, ℝ)) : E → ℝ) =
        fun x => lineDeriv ℝ (ψ : E → ℝ) x u := fun u ψ => by
    funext x
    simp only [TestFunction.lineDerivCLM_apply, le_top, ite_true]
  ext x
  rw [h1, h1, h1, h1]
  exact lineDeriv_lineDeriv_comm φ.contDiff w v x

/-- **The first-order operator `∑ᵢ Mᵢ ∂_{vᵢ}` on distributions**, for directions `vᵢ` of the base
space and continuous linear maps `Mᵢ` of the values. -/
def distributionalDiracWith (v : ι → E) (M : ι → F →L[ℝ] G) :
    𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, G) :=
  ∑ i, (Distribution.mapCLM (M i)).comp (Distribution.lineDerivCLM (v i))

/-- `∑ᵢ Mᵢ ∂_{vᵢ} T` as a sum of distributions. -/
theorem distributionalDiracWith_eq_sum (v : ι → E) (M : ι → F →L[ℝ] G) (T : 𝓓'(Ω, F)) :
    distributionalDiracWith v M T =
      ∑ i, Distribution.mapCLM (M i) (Distribution.lineDerivCLM (v i) T) := by
  rw [distributionalDiracWith, sum_apply]
  rfl

/-- `(∑ᵢ Mᵢ ∂_{vᵢ} T)(φ) = ∑ᵢ Mᵢ(−T(∂_{vᵢ} φ))`. -/
theorem distributionalDiracWith_apply (v : ι → E) (M : ι → F →L[ℝ] G) (T : 𝓓'(Ω, F))
    (φ : 𝓓(Ω, ℝ)) :
    distributionalDiracWith v M T φ =
      ∑ i, M i (-T (TestFunction.lineDerivCLM ℝ (v i) φ)) := by
  simp [distributionalDiracWith, Distribution.lineDerivCLM_apply]

/-- **Continuity on test functions**: if `T_k(ψ) → S(ψ)` for every `ψ`, then
`(∑ Mᵢ ∂_{vᵢ} T_k)(φ) → (∑ Mᵢ ∂_{vᵢ} S)(φ)`. -/
theorem tendsto_distributionalDiracWith_apply (v : ι → E) (M : ι → F →L[ℝ] G) {α : Type*}
    {l : Filter α} {T : α → 𝓓'(Ω, F)} {S : 𝓓'(Ω, F)}
    (h : ∀ ψ, Tendsto (fun k => T k ψ) l (𝓝 (S ψ))) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k => distributionalDiracWith v M (T k) φ) l
      (𝓝 (distributionalDiracWith v M S φ)) := by
  simp only [distributionalDiracWith_apply]
  exact tendsto_finsetSum _ fun i _ => ((M i).continuous.tendsto _).comp (h _).neg

/-- **Intertwining**: if `W Mᵢ = M'ᵢ A` for every `i`, then
`W (∑ Mᵢ ∂_{vᵢ} T) = ∑ M'ᵢ ∂_{vᵢ} (A T)`. -/
theorem mapCLM_distributionalDiracWith (v : ι → E) {M : ι → F →L[ℝ] G} {M' : ι → F' →L[ℝ] G'}
    (W : G →L[ℝ] G') (A : F →L[ℝ] F') (h : ∀ i x, W (M i x) = M' i (A x)) (T : 𝓓'(Ω, F)) :
    Distribution.mapCLM W (distributionalDiracWith v M T) =
      distributionalDiracWith v M' (Distribution.mapCLM A T) := by
  ext φ : 1
  simp only [Distribution.mapCLM_apply, distributionalDiracWith_apply, map_sum, map_neg, h]

/-- The intertwining for the iterates, `W` commuting `Mᵢ` into `M'ᵢ`. -/
theorem mapCLM_distributionalDiracWith_iterate (v : ι → E) {M : ι → F →L[ℝ] F}
    {M' : ι → F' →L[ℝ] F'} (W : F →L[ℝ] F') (h : ∀ i x, W (M i x) = M' i (W x)) (j : ℕ)
    (T : 𝓓'(Ω, F)) :
    Distribution.mapCLM W ((distributionalDiracWith v M)^[j] T) =
      (distributionalDiracWith v M')^[j] (Distribution.mapCLM W T) := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      mapCLM_distributionalDiracWith v W W h]

/-- **Two such operators with commuting coefficients commute.** -/
theorem distributionalDiracWith_comm (v : ι → E) (w : κ → E) {M : ι → F →L[ℝ] F}
    {N : κ → F →L[ℝ] F} (h : ∀ i j x, M i (N j x) = N j (M i x)) (T : 𝓓'(Ω, F)) :
    distributionalDiracWith v M (distributionalDiracWith w N T) =
      distributionalDiracWith w N (distributionalDiracWith v M T) := by
  ext φ : 1
  simp only [distributionalDiracWith_apply, map_sum, map_neg, neg_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [h, testFunction_lineDerivCLM_comm]

/-- **`∑ Mᵢ ∂_{vᵢ}` commutes with every line derivative.** -/
theorem distributionalDiracWith_lineDerivCLM (v : ι → E) (M : ι → F →L[ℝ] G) (w : E)
    (T : 𝓓'(Ω, F)) :
    distributionalDiracWith v M (Distribution.lineDerivCLM w T) =
      Distribution.lineDerivCLM w (distributionalDiracWith v M T) := by
  ext φ : 1
  simp only [distributionalDiracWith_apply, Distribution.lineDerivCLM_apply, map_neg,
    neg_neg, Finset.sum_neg_distrib, testFunction_lineDerivCLM_comm w]

end ClassicalAnalysis
