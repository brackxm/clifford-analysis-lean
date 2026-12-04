/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsSurjective
public import CliffordAnalysis.Smooth.SpinorForms.SpinorFormsSmooth

/-!
# Degree `0` of the complex of monogenic forms on `ℝ^m`

[DSS92, IV.4, Theorem 4.4, p. 379]: in degree `0`, `H^0(ℝ^m, S)` is the space of constants, and so
is the homology of the complex of monogenic forms: a smooth monogenic `0`-form `f` with `d f = 0`
is constant, and conversely.

* `eq_of_smoothPartial_eq_zero` — a smooth function on `ℝ^m` with all coordinate derivatives zero
  is constant (the mean value theorem on the convex set `ℝ^m`).
* `formDeriv_zeroForm_eq_zero_iff` — `d f = 0` exactly when every `∂_i f = 0`.
* `formDeriv_zeroForm_eq_zero_iff_const` — the closed smooth `0`-forms are the constants.
* `isMonogenicForm_closed_zero_iff` — **degree `0` of the monogenic complex**: a `0`-form is a
  closed monogenic form exactly when it is a constant, `m ≥ 1`, for both `M` and `M̃`.

## Deviations from the source

The source's statement is through `H^0(Ω, S)` on a domain; here `Ω = ℝ^m`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- A smooth function on `ℝ^m` whose coordinate derivatives all vanish is constant. -/
theorem eq_of_smoothPartial_eq_zero {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (h : ∀ i, smoothPartial i f = 0) (x y : EuclideanPoint m) :
    f x = f y := by
  have hd := hf.differentiable_cliffordCoordinates
  have hz : ∀ z, fderiv ℝ (cliffordCoordinates f) z = 0 := by
    intro z
    ext1 v
    have hv : v = ∑ i, v i • standardBasisVector i := by
      funext j
      simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [map_smul, ← cliffordCoordinates_smoothPartial_apply i f z (hd z), h i,
      cliffordCoordinates_apply, Pi.zero_apply, map_zero, smul_zero]
  have hc := is_const_of_fderiv_eq_zero hd hz x y
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply] at hc
  exact (euclideanCliffordCoordinateEquiv m).injective hc

/-- `d f = 0` for a smooth function exactly when every `∂_i f = 0`. -/
theorem formDeriv_zeroForm_eq_zero_iff (f : smoothCliffordSubmodule m) :
    formDeriv (smoothPartialLinear m) (zeroForm f) = 0 ↔
      ∀ i, smoothPartial i (f : EuclideanPoint m → EuclideanCliffordAlgebra m) = 0 := by
  constructor
  · intro h i
    have := congrFun h {i}
    rw [formDeriv_zeroForm_singleton, Pi.zero_apply] at this
    rw [← smoothPartialLinear_coe, this]
    rfl
  · intro h
    funext B
    refine sum_eq_zero fun i hi => ?_
    by_cases hB : B.erase i = ∅
    · have hD : smoothPartialLinear m i f = 0 := Subtype.ext (by
        rw [smoothPartialLinear_coe, h i]; rfl)
      simp only [zeroForm, hB, ↓reduceIte, hD, smul_zero]
    · simp only [zeroForm, hB, ↓reduceIte, map_zero, smul_zero]

/-- **The closed smooth `0`-forms on `ℝ^m` are the constants.** -/
theorem formDeriv_zeroForm_eq_zero_iff_const (f : smoothCliffordSubmodule m) :
    formDeriv (smoothPartialLinear m) (zeroForm f) = 0 ↔
      ∃ c : EuclideanCliffordAlgebra m,
        (f : EuclideanPoint m → EuclideanCliffordAlgebra m) = fun _ => c := by
  rw [formDeriv_zeroForm_eq_zero_iff]
  constructor
  · intro h
    exact ⟨(f : EuclideanPoint m → EuclideanCliffordAlgebra m) 0,
      funext fun x => eq_of_smoothPartial_eq_zero f.2 h x 0⟩
  · rintro ⟨c, hc⟩ i
    rw [hc]
    exact smoothPartial_const i c

/-- **Degree `0` of the complex of monogenic forms on `ℝ^m`** ([DSS92, IV.4, Theorem 4.4,
p. 379]): for `m ≥ 1` and either middle splitting, a `0`-form is a closed monogenic form exactly
when it is a constant function. -/
theorem isMonogenicForm_closed_zero_iff (hm : 1 ≤ m) (b : Bool)
    {w : Finset (Fin m) → smoothCliffordSubmodule m} (hw : IsHomogeneousForm 0 w) :
    (IsMonogenicForm (smoothPartialLinear m) b 0 w ∧ formDeriv (smoothPartialLinear m) w = 0) ↔
      ∃ c : EuclideanCliffordAlgebra m,
        ((w ∅ : smoothCliffordSubmodule m) : EuclideanPoint m → EuclideanCliffordAlgebra m) =
          fun _ => c := by
  rw [eq_zeroForm_of_isHomogeneousForm_zero hw, ← formDeriv_zeroForm_eq_zero_iff_const]
  simp only [zeroForm, ↓reduceIte]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← eq_zeroForm_of_isHomogeneousForm_zero hw] at h ⊢
  refine isMonogenicForm_of_formDeriv_zero _ hm hw ?_
  rw [h]
  exact isMonogenicForm_zero _ b 1

end CliffordAnalysis
