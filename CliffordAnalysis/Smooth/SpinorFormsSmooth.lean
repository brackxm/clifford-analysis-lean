/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Euclidean.SpinorFormsDifferential
import CliffordAnalysis.Smooth.Laplacian

/-!
# Smooth `Cl_{0,m}`-valued differential forms on `ℝ^m`

[DSS92, IV.2, Definition 2.2 and Lemma 2.3, p. 369]: the forms of `SpinorFormsDifferential.lean`
with smooth `Cl_{0,m}`-valued coefficient functions, `w : Finset (Fin m) → C^∞(ℝ^m; Cl_{0,m})`,
the coordinate derivatives being `smoothPartialLinear` on the Clifford module of smooth functions
(`smoothCliffordSubmodule`). The de Rham differential and the Dirac operator on these forms are
the classical ones, and the identities of §2 hold unconditionally.

* `coe_formDeriv_smoothPartialLinear` — `(d w)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) ∂_i w_{B∖{i}}`, with the
  library's `smoothPartial`.
* `coe_formDirac_smoothPartialLinear` — `(∂_x w)_A = smoothDirac w_A`.
* `formDeriv_formDeriv_smoothPartialLinear` — **`d² = 0`** for smooth forms (Clairaut).
* `coe_diracContract_formDeriv_zeroForm` — `∂_x ⌟ d f = smoothDirac f` for a smooth function.
* `smoothMonogenic_iff_diracContract_formDeriv_zeroForm` — a smooth `f` is monogenic exactly when
  `∂_x ⌟ d f = 0`.

## Deviations from the source

The forms are defined on all of `ℝ^m`; the source's forms live on an open set `Ω`, which is
`SpinorFormsLocal.lean`.

See the reference key in `references.md`.
-/

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-- The de Rham differential of a smooth form, coefficientwise through `smoothPartial`. -/
theorem coe_formDeriv_smoothPartialLinear (w : Finset (Fin m) → smoothCliffordSubmodule m)
    (B : Finset (Fin m)) :
    ((formDeriv (smoothPartialLinear m) w B : smoothCliffordSubmodule m) :
      EuclideanPoint m → EuclideanCliffordAlgebra m) =
      ∑ i ∈ B, formSign i (B.erase i) • smoothPartial i (w (B.erase i) : _ → _) := by
  simp only [formDeriv, Submodule.coe_sum, SetLike.val_smul, smoothPartialLinear_coe]

/-- **The Dirac operator on a smooth form** is `smoothDirac` on each coefficient. -/
theorem coe_formDirac_smoothPartialLinear (w : Finset (Fin m) → smoothCliffordSubmodule m)
    (A : Finset (Fin m)) :
    ((formDirac (smoothPartialLinear m) w A : smoothCliffordSubmodule m) :
      EuclideanPoint m → EuclideanCliffordAlgebra m) =
      smoothDirac (w A : EuclideanPoint m → EuclideanCliffordAlgebra m) :=
  coe_dirac_smoothPartialLinear (w A)

/-- **`d² = 0`** for smooth forms: the coordinate derivatives of smooth functions commute. -/
theorem formDeriv_formDeriv_smoothPartialLinear (w : Finset (Fin m) → smoothCliffordSubmodule m) :
    formDeriv (smoothPartialLinear m) (formDeriv (smoothPartialLinear m) w) =
      (0 : Finset (Fin m) → smoothCliffordSubmodule m) :=
  formDeriv_formDeriv _ (smoothPartialLinear_comm (n := m)) w

/-- `∂_x ⌟ d f = ∂_x f` for a smooth function `f`. -/
theorem coe_diracContract_formDeriv_zeroForm (f : smoothCliffordSubmodule m) :
    ((diracContract (formDeriv (smoothPartialLinear m) (zeroForm f)) ∅ :
        smoothCliffordSubmodule m) : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      smoothDirac (f : EuclideanPoint m → EuclideanCliffordAlgebra m) := by
  rw [diracContract_formDeriv_zeroForm]
  exact coe_dirac_smoothPartialLinear f

/-- A smooth function is monogenic exactly when `∂_x ⌟ d f = 0`. -/
theorem smoothMonogenic_iff_diracContract_formDeriv_zeroForm (f : smoothCliffordSubmodule m) :
    SmoothMonogenic (f : EuclideanPoint m → EuclideanCliffordAlgebra m) ↔
      diracContract (formDeriv (smoothPartialLinear m) (zeroForm f)) ∅ = 0 := by
  rw [← Subtype.coe_inj, coe_diracContract_formDeriv_zeroForm]
  exact ⟨fun h => h.2, fun h => ⟨f.2, h⟩⟩

end CliffordAnalysis
