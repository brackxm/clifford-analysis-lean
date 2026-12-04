/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Morera

/-!
# `C¹` solutions of `(∂₀ + D) F = 0` are monogenic

In the `(x₀, x)` model a function with coordinates of class `C¹` on an open set `O` and
`(∂₀ + D) F = 0` there is `C^∞`, so monogenic on `O` in the sense of `SmoothCKMonogenicOnNhd`
[DSS92, II.0.2.1, Corollary 2, p. 145; II.0.2.3, Theorem 1, p. 150]: Stokes' formula with the
constant `1` on the left makes its flux through every box vanish, and Morera's theorem gives the
rest.

* `smoothCKRightDirac_const` — `1 (∂₀ + D) = 0`, the constants are right monogenic;
* `ckNormalMul_euclideanCliffordCoordinateEquiv` — the normal generators act in coordinates as
  left multiplications by `ckNormal i`;
* `ckBoxFluxMul_one` — the two-sided flux `∫_{∂[a, b]} 1 dσ F` is the flux `∫_{∂[a, b]} dσ F`;
* `smoothCKMonogenicOnNhd_of_contDiffOn_one` — **`C¹` solutions are monogenic**, `n ≥ 1`.

## Deviations from the source

The source states Cauchy's theorem for `C¹` solutions [DSS92, II.0.2.1, Corollary 2, p. 145]
and Morera's theorem for continuous functions [DSS92, II.0.2.3, Theorem 1, p. 150]; the
regularity statement here is their combination, not a separate statement of the source. It is
needed because `SmoothCKMonogenicOnNhd` asks for `C^∞` coordinates. Morera's theorem in the library
needs `n ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The constants are right monogenic**: `c (∂₀ + D) = 0`. -/
theorem smoothCKRightDirac_const (c : EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (fun _ => c) p = 0 := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hd : DifferentiableAt ℝ (ckCoordinates fun _ : ℝ × EuclideanPoint n => c) p :=
    differentiableAt_const (euclideanCliffordCoordinateEquiv n c)
  rw [euclideanCliffordCoordinateEquiv_smoothCKRightDirac hd, map_zero]
  have h0 : fderiv ℝ (ckCoordinates fun _ : ℝ × EuclideanPoint n => c) p = 0 :=
    fderiv_const_apply (euclideanCliffordCoordinateEquiv n c)
  simp [h0]

/-- The normal generators act in coordinates as left multiplication by `ckNormal i`. -/
theorem ckNormalMul_euclideanCliffordCoordinateEquiv (i : Fin (n + 1))
    (v : EuclideanCliffordAlgebra n) :
    ckNormalMul i (euclideanCliffordCoordinateEquiv n v) =
      euclideanCliffordCoordinateEquiv n (ckNormal i * v) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ckNormalMul, ckNormal]
  · simp [ckNormalMul, ckNormal, cliffordCoordinateMulι]

/-- **The two-sided flux with `1` on the left is the flux**: `∫_{∂[a, b]} 1 dσ F = ∫_{∂[a, b]} dσ F`
for `F` with coordinates continuous on the box. -/
theorem ckBoxFluxMul_one {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContinuousOn (ckCoordinates F ∘ ckPointEquiv n) (Icc a b)) :
    ckBoxFluxMul a b (fun _ => 1) F = ckBoxFlux a b (ckCoordinates F ∘ ckPointEquiv n) := by
  unfold ckBoxFluxMul ckBoxFlux
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, ← (ckNormalMul i).integral_comp_comm (integrableOn_face hF i ⟨hab i, le_rfl⟩),
    ← (ckNormalMul i).integral_comp_comm (integrableOn_face hF i ⟨le_rfl, hab i⟩)]
  simp only [one_mul, Function.comp_apply, ckCoordinates,
    ckNormalMul_euclideanCliffordCoordinateEquiv]

/-- **`C¹` solutions of `(∂₀ + D) F = 0` are monogenic** [DSS92, II.0.2.1, Corollary 2, p. 145;
II.0.2.3, Theorem 1, p. 150], `n ≥ 1`: `F` with coordinates of class `C¹` on an open `O` and
`(∂₀ + D) F = 0` on `O` is `C^∞` there; its flux through every box in `O` vanishes by Stokes'
formula with `1` on the left (`ckBoxFluxMul_eq_zero`), and Morera's theorem applies
(`smoothCKMonogenicOnNhd_of_ckBoxFlux_eq_zero`). -/
theorem smoothCKMonogenicOnNhd_of_contDiffOn_one (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)}
    (hO : IsOpen O) (hF : ContDiffOn ℝ 1 (ckCoordinates F) O)
    (hD : ∀ p ∈ O, smoothCKDirac F p = 0) :
    SmoothCKMonogenicOnNhd F O := by
  refine smoothCKMonogenicOnNhd_of_ckBoxFlux_eq_zero hn hO hF.continuousOn
    fun a b hab hsub => ?_
  have hc : ContinuousOn (ckCoordinates F ∘ ckPointEquiv n) (Icc a b) :=
    hF.continuousOn.comp (ckPointEquiv n).continuous.continuousOn hsub
  rw [← ckBoxFluxMul_one hab hc]
  have h1 : ContDiffOn ℝ 1 (ckCoordinates fun _ : ℝ × EuclideanPoint n =>
      (1 : EuclideanCliffordAlgebra n)) O :=
    contDiffOn_const (c := euclideanCliffordCoordinateEquiv n 1)
  exact ckBoxFluxMul_eq_zero hab hO hsub h1 hF (fun p _ => smoothCKRightDirac_const 1 p) hD

end CliffordAnalysis
