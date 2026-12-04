/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.HypersurfaceSzego

/-!
# Quantitative scalar and Clifford quadratic-form bounds for the actual Szego kernel

This is a consequence of the existing project's reproducing identity and
Hilbert-space norm formulas.  It does not assume any domain-variation theorem
and contains no `sorry`.

The surface measure is supported on the boundary, so its mass on `univ` is the
boundary area.  Reproduction of the constant function and Cauchy--Schwarz give
`1 ≤ ‖S_x‖² * area`.  The existing scalar-diagonal identity then gives the
claimed lower bound in every dimension covered by the original library.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open ClassicalAnalysis CliffordAnalysis

namespace CliffordAnalysis.SzegoDiagonals.ExistingLowerBound

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- The existing surface measure has the same mass on the ambient space and
on the boundary. -/
theorem surface_area_eq_boundary :
    D.surfaceMeasure.real univ = D.surfaceMeasure.real D.boundary := by
  simp only [measureReal_def]
  rw [measure_congr (ae_eq_univ.2 D.surfaceMeasure_compl_boundary).symm]

/-- Reproduction of the scalar constant implies that the boundary area is
strictly positive whenever the domain contains the evaluation point. -/
theorem surface_area_pos (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    0 < D.surfaceMeasure.real univ := by
  let k := szegoKernelL2 D hn x
  let c := boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1))
  have hinner : ⟪k, c⟫_ℝ = 1 := by
    dsimp [k, c]
    rw [← cliffordScalarCoord_cliffordInnerL2,
      cliffordInnerL2_szegoKernelL2_one hn hx, cliffordScalarCoord_one]
  have hc : c ≠ 0 := by
    intro hzero
    rw [hzero, inner_zero_right] at hinner
    norm_num at hinner
  rw [surface_area_eq_boundary D, ← norm_boundaryL2_one_sq (D := D)]
  exact pow_pos (norm_pos_iff.mpr hc) 2

/-- The manuscript's dimension-independent quantitative scalar lower bound,
proved for the actual existing Szego kernel without new analytic assumptions. -/
theorem scalar_diagonal_lower_bound (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    1 / D.surfaceMeasure.real univ ≤
      cliffordScalarCoord (n + 1) (hypersurfaceSzegoKernel D hn x x) := by
  let k := szegoKernelL2 D hn x
  let c := boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1))
  have hinner : ⟪k, c⟫_ℝ = 1 := by
    dsimp [k, c]
    rw [← cliffordScalarCoord_cliffordInnerL2,
      cliffordInnerL2_szegoKernelL2_one hn hx, cliffordScalarCoord_one]
  have harea : ‖c‖ ^ 2 = D.surfaceMeasure.real univ := by
    dsimp [c]
    rw [norm_boundaryL2_one_sq, surface_area_eq_boundary D]
  have hCS := real_inner_mul_inner_self_le k c
  simp only [hinner, one_mul, real_inner_self_eq_norm_sq, harea] at hCS
  have hbound : 1 / D.surfaceMeasure.real univ ≤ ‖k‖ ^ 2 :=
    (div_le_iff₀ (surface_area_pos D hn hx)).mpr hCS
  rw [cliffordScalarCoord_hypersurfaceSzegoKernel_self]
  exact hbound

/-- The stronger quantitative bound on every Clifford quadratic form.  Thus
the lower bound controls the full kernel, even when its diagonal is non-scalar.
It follows by applying Cauchy--Schwarz to `S_x c` and the constant function `c`.
-/
theorem clifford_quadratic_lower_bound (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D)
    (a : EuclideanCliffordAlgebra (n + 1)) :
    cliffordScalarCoord (n + 1) (cliffordConj a * a) /
        D.surfaceMeasure.real univ ≤
      cliffordScalarCoord (n + 1)
        (cliffordConj a * hypersurfaceSzegoKernel D hn x x * a) := by
  by_cases ha : a = 0
  · simp [ha]
  let k := szegoKernelL2 D hn x
  let c := boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1))
  let f := mulRightL2 D a k
  let g := mulRightL2 D a c
  let M := cliffordScalarCoord (n + 1) (cliffordConj a * a)
  have hM : 0 < M := cliffordScalarCoord_cliffordConj_mul_self_pos ha
  have hinner : ⟪f, g⟫_ℝ = M := by
    dsimp [f, g, k, c, M]
    rw [← cliffordScalarCoord_cliffordInnerL2,
      cliffordInnerL2_mulRightL2, cliffordInnerL2_szegoKernelL2_one hn hx, mul_one]
  have hnormg : ‖g‖ ^ 2 = D.surfaceMeasure.real univ * M := by
    rw [← real_inner_self_eq_norm_sq, ← cliffordScalarCoord_cliffordInnerL2]
    dsimp [g, c, M]
    rw [cliffordInnerL2_mulRightL2, cliffordInnerL2_one_one,
      mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul,
      ← surface_area_eq_boundary D]
  have hCS := real_inner_mul_inner_self_le f g
  simp only [hinner, real_inner_self_eq_norm_sq, hnormg] at hCS
  have hproduct : M ≤ ‖f‖ ^ 2 * D.surfaceMeasure.real univ := by
    apply (mul_le_mul_iff_of_pos_right hM).mp
    simpa only [mul_assoc] using hCS
  have hbound : M / D.surfaceMeasure.real univ ≤ ‖f‖ ^ 2 :=
    (div_le_iff₀ (surface_area_pos D hn hx)).mpr hproduct
  rw [cliffordScalarCoord_conj_mul_hypersurfaceSzegoKernel_self_mul]
  exact hbound

/-- The Clifford positive-cone form of the manuscript's lower bound:
`S(x,x) - area⁻¹ 1` has nonnegative quadratic form in every Clifford direction.
The original library separately supplies self-conjugacy of `S(x,x)`.
-/
theorem shifted_diagonal_quadratic_nonneg (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D)
    (a : EuclideanCliffordAlgebra (n + 1)) :
    0 ≤ cliffordScalarCoord (n + 1)
      (cliffordConj a *
        (hypersurfaceSzegoKernel D hn x x -
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1))
            (D.surfaceMeasure.real univ)⁻¹) * a) := by
  rw [mul_sub, sub_mul, map_sub, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul]
  apply sub_nonneg.mpr
  simpa only [div_eq_mul_inv, mul_comm] using
    clifford_quadratic_lower_bound D hn hx a

end CliffordAnalysis.SzegoDiagonals.ExistingLowerBound
