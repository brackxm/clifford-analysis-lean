/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Fourier kernel as the solution of `∂_{y_j} K = −i x_j K`

Clifford-free.  [DBDS11, §1, formulation F2, p. 2]: for fixed `x ∈ ℝᵐ` the classical Fourier
kernel `K(x, y) = e^{−i⟨x, y⟩}` solves the system `∂_{y_j} K(x, y) = −i x_j K(x, y)`,
`j = 1, …, m`, and every differentiable solution is `K(x, 0) e^{−i⟨x, y⟩}`: the solution is unique
up to a multiplicative constant.

## Main results

* `hasFDerivAt_cexp_neg_I_inner` — the plane wave solves the system.
* `eq_mul_cexp_of_hasFDerivAt` — **uniqueness** up to the constant `K(0)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The plane wave solves the system**: `D_y e^{−i⟨x, y⟩} v = −i⟨x, v⟩ e^{−i⟨x, y⟩}`, in
particular `∂_{y_j} e^{−i⟨x, y⟩} = −i x_j e^{−i⟨x, y⟩}`. -/
theorem hasFDerivAt_cexp_neg_I_inner (x y : E) :
    HasFDerivAt (fun y : E => Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))))
      (Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))) •
        (-Complex.I) • ((Complex.ofRealCLM).comp (innerSL ℝ x))) y := by
  have h : HasFDerivAt (fun y : E => -(Complex.I * (⟪x, y⟫ : ℂ)))
      ((-Complex.I) • ((Complex.ofRealCLM).comp (innerSL ℝ x))) y := by
    have h1 := ((Complex.ofRealCLM).comp (innerSL ℝ x)).hasFDerivAt (x := y)
    have h2 := h1.const_smul (-Complex.I)
    convert h2 using 1
    funext v
    simp [neg_mul]
  exact h.cexp

/-- **Uniqueness [DBDS11, F2]**: a differentiable `K : ℝᵐ → ℂ` with
`D K(y) v = −i⟨x, v⟩ K(y)` for all `y`, `v` (i.e. `∂_{y_j} K = −i x_j K`, `j = 1, …, m`) is
`K(0) e^{−i⟨x, y⟩}`. -/
theorem eq_mul_cexp_of_hasFDerivAt {x : E} {K : E → ℂ} {K' : E → E →L[ℝ] ℂ}
    (hK : ∀ y, HasFDerivAt K (K' y) y)
    (hsys : ∀ y v, K' y v = -(Complex.I * (⟪x, v⟫ : ℂ)) * K y) (y : E) :
    K y = K 0 * Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))) := by
  set g : E → ℂ := fun y => K y * Complex.exp (Complex.I * (⟪x, y⟫ : ℂ))
  have hg : ∀ y, HasFDerivAt g (0 : E →L[ℝ] ℂ) y := by
    intro y
    have he : HasFDerivAt (fun y : E => Complex.exp (Complex.I * (⟪x, y⟫ : ℂ)))
        (Complex.exp (Complex.I * (⟪x, y⟫ : ℂ)) •
          Complex.I • ((Complex.ofRealCLM).comp (innerSL ℝ x))) y := by
      have h1 := ((Complex.ofRealCLM).comp (innerSL ℝ x)).hasFDerivAt (x := y)
      have h2 := (h1.const_smul Complex.I).cexp
      convert h2 using 2 <;> simp
    have h := (hK y).mul he
    convert h using 1
    ext v
    simp [hsys]
    ring
  have hc : ∀ y, g y = g 0 := fun y =>
    is_const_of_fderiv_eq_zero (fun y => (hg y).differentiableAt)
      (fun y => (hg y).fderiv) y 0
  have h := hc y
  simp only [g, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at h
  calc K y = K y * Complex.exp (Complex.I * (⟪x, y⟫ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = K 0 * Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))) := by rw [h]

end ClassicalAnalysis
