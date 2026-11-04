/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordFunctionals

/-!
# Right `Cl_{0,n}`-linear functionals

[DB78, Proposition 1.1], the right-handed form of [BDS82, 2.8]: on a right `Cl_{0,n}`-module `X`
(a module over the opposite algebra), a right `Cl_{0,n}`-linear functional `T : X → Cl_{0,n}`,
`T(fλ) = T(f)λ`, gives the real-linear functional `τ_e T = τ(T(·))` (`cliffordRightTraceFunctional`),
and `T = 0` iff `τ_e T = 0` (`cliffordRightLinear_eq_zero_iff`): for `f` fixed,
`λ ↦ τ(T(f)λ) = τ_e T(fλ)` vanishes, and the trace is non-singular.

The paper's own statements: `Literature/DelangheBrackx1978HilbertModules.lean`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n)ᵐᵒᵖ X]

/-- `τ_e T = τ(T(·))`, real-linear for a right `Cl_{0,n}`-linear `T`. -/
def cliffordRightTraceFunctional
    (T : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n) : X →ₗ[ℝ] ℝ :=
  (cliffordTrace n).comp (T.restrictScalars ℝ)

theorem cliffordRightTraceFunctional_apply
    (T : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n) (f : X) :
    cliffordRightTraceFunctional T f = cliffordTrace n (T f) :=
  rfl

/-- **[DB78, Proposition 1.1]**: a right `Cl_{0,n}`-linear functional `T` vanishes iff `τ_e T`
does. -/
theorem cliffordRightLinear_eq_zero_iff
    (T : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n) :
    T = 0 ↔ cliffordRightTraceFunctional T = 0 := by
  refine ⟨fun h => by rw [h]; ext; simp [cliffordRightTraceFunctional_apply], fun h => ?_⟩
  ext f
  rw [LinearMap.zero_apply]
  refine eq_zero_of_forall_cliffordTrace_mul_eq_zero fun b => ?_
  have hb := LinearMap.congr_fun h (MulOpposite.op b • f)
  rw [cliffordRightTraceFunctional_apply, LinearMap.map_smul, LinearMap.zero_apply] at hb
  rw [← hb]
  rfl

end CliffordAnalysis
