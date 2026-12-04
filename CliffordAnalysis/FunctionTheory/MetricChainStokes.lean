/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.MetricFormBridge
public import ClassicalAnalysis.Forms.SingularChain

/-!
# Stokes's theorem for Clifford forms on oriented `k`-surfaces

[BDeSS06f, Theorem 3.1]: an oriented `k`-surface of `ℝᵐ` is read as a smooth singular `k`-chain
`c` (`ClassicalAnalysis.SingularChain`), the integral of the degree-`k` part of a Clifford form
`F = ∑_A F_A dx^A` over it as `∫_c F = ∑ nᵢ ∫_{Δᵏ} σᵢ*F` through the bridge to mathlib forms
(`cliffordFormAlt`, `CliffordAnalysis/FunctionTheory/MetricFormBridge.lean`):

* `cliffordChainIntegral c F` — **`∫_c F`**, in Clifford co-ordinates;
* `chainIntegral_congr` — the chain integral depends only on the form along the simplices;
* `cliffordChainIntegral_formExtDeriv` — **Stokes's theorem** `∫_{∂c} F = ∫_c dF` for a
  `(k − 1)`-form `F` of class `C¹` on an open set containing the simplices of `c`, every `k ≥ 1`,
  from Stokes on the standard simplex (`ClassicalAnalysis/Forms/SimplexStokes.lean`) and the
  agreement `cliffordFormAlt_formExtDeriv` of `formExtDeriv` with mathlib's `extDeriv`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Set ClassicalAnalysis MeasureTheory

namespace CliffordAnalysis

variable {m : ℕ}

/-- **The integral `∫_c F` of a Clifford form over a smooth singular `k`-chain**: the chain integral
of its degree-`k` part, in Clifford co-ordinates. -/
def cliffordChainIntegral {k : ℕ} (c : SingularChain (EuclideanPoint m) k) (F : CliffordForm m) :
    EuclideanCliffordCoordinates m :=
  chainIntegral c (cliffordFormAlt k F)

/-- The chain integral only sees the form on a set containing the images of the simplices. -/
theorem chainIntegral_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ} {ω₁ ω₂ : E → E [⋀^Fin p]→L[ℝ] F}
    {U : Set E} (h : EqOn ω₁ ω₂ U) (c : SingularChain E p)
    (hc : ∀ σ ∈ c.support, MapsTo σ.1 (simplexSet p) U) :
    chainIntegral c ω₁ = chainIntegral c ω₂ := by
  refine Finsupp.sum_congr fun σ hσ => ?_
  congr 1
  refine setIntegral_congr_fun (measurableSet_simplexSet p) fun x hx => ?_
  simp only [formPullback, h (hc σ hσ hx)]

/-- **Stokes's theorem for Clifford forms on oriented `k`-surfaces** (Theorem 3.1):
`∫_{∂c} F = ∫_c dF` for a smooth singular `k`-chain `c` and a `(k − 1)`-form `F` whose
coefficients are `C¹` on an open set containing the simplices of `c`. -/
theorem cliffordChainIntegral_formExtDeriv {p : ℕ} {F : CliffordForm m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U)
    (hF : ∀ A : Finset (Fin m), A.card = p → ContDiffOn ℝ 1 (cliffordCoordinates (F A)) U)
    (c : SingularChain (EuclideanPoint m) (p + 1))
    (hc : ∀ σ ∈ c.support, MapsTo σ.1 (simplexSet (p + 1)) U) :
    cliffordChainIntegral (chainBoundary c) F = cliffordChainIntegral c (formExtDeriv F) := by
  have hd : EqOn (cliffordFormAlt (p + 1) (formExtDeriv F)) (extDeriv (cliffordFormAlt p F)) U :=
    fun x hx => cliffordFormAlt_formExtDeriv fun A hA =>
      ((hF A hA).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [cliffordChainIntegral, cliffordChainIntegral, chainIntegral_congr hd c hc,
    chainIntegral_extDeriv hU (contDiffOn_cliffordFormAlt hF) c hc]

end CliffordAnalysis
