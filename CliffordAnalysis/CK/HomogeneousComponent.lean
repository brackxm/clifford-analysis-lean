/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.FischerForm
public import CliffordAnalysis.CK.Dirac
public import CliffordAnalysis.CK.Homogeneous

/-!
# Homogeneous components of CK polynomials

mathlib's `MvPolynomial.homogeneousComponent d`, tensored with the identity of `Cl_{0,n}`, gives
the degree-`d` component of a polynomial on `ℝ^{n+1}` (`ckHomogeneousComponent`), the CK analogue
of `cliffordHomogeneousComponent`. It lands in the degree-`d` piece, the components add up to the
polynomial, and every partial derivative, hence the CK operator `∂₀ + D`, lowers the index by one
(`ckDirac_ckHomogeneousComponent_succ`). So the homogeneous components of a monogenic polynomial
are monogenic, and a monogenic polynomial of degree `κ` is the sum of `κ + 1` homogeneous monogenic
polynomials `P₀, …, P_κ` (`eq_sum_ckHomogeneousComponent_of_ckDirac_eq_zero`), the reduction
[Pen13, p. 3] opens its main theorem with.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The degree-`d` homogeneous component of a CK polynomial. -/
def ckHomogeneousComponent (d : ℕ) :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)
    (homogeneousComponent d : MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ)

@[simp]
theorem ckHomogeneousComponent_tmul (d : ℕ) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckHomogeneousComponent d (CKPolynomial.tmul a p) =
      CKPolynomial.tmul a (homogeneousComponent d p) :=
  rfl

/-- The degree-`d` component lies in the degree-`d` piece. -/
theorem ckHomogeneousComponent_mem (d : ℕ) (F : CKPolynomial n) :
    ckHomogeneousComponent d F ∈ homogeneousCKSubmodule n d := by
  induction F using TensorProduct.inductionOn with
  | tmul a p => exact CKPolynomial.tmul_mem_homogeneous a (homogeneousComponent_isHomogeneous d p)
  | add F G hF hG => rw [map_add]; exact Submodule.add_mem _ hF hG

/-- A CK polynomial is the sum of its homogeneous components up to any large enough degree. -/
theorem exists_sum_ckHomogeneousComponent (F : CKPolynomial n) :
    ∃ N, ∀ D, N ≤ D → ∑ d ∈ Finset.range (D + 1), ckHomogeneousComponent d F = F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      refine ⟨p.totalDegree, fun D hD => ?_⟩
      change ∑ d ∈ Finset.range (D + 1),
          ckHomogeneousComponent d (CKPolynomial.tmul a p) = CKPolynomial.tmul a p
      simp only [ckHomogeneousComponent_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD), sum_homogeneousComponent,
        Finset.sum_eq_zero, add_zero]
      intro d hd
      exact homogeneousComponent_eq_zero d p (by simp at hd; omega)
  | add F G hF hG =>
      obtain ⟨N, hN⟩ := hF
      obtain ⟨M, hM⟩ := hG
      refine ⟨max N M, fun D hD => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hN D (le_of_max_le_left hD), hM D (le_of_max_le_right hD)]

/-- **A partial derivative lowers the index**: `∂ᵥ (F_{d+1}) = (∂ᵥ F)_d`. -/
theorem ckPartialDerivative_ckHomogeneousComponent_succ (v : Option (Fin n)) (d : ℕ)
    (F : CKPolynomial n) :
    ckPartialDerivative v (ckHomogeneousComponent (d + 1) F) =
      ckHomogeneousComponent d (ckPartialDerivative v F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change ckPartialDerivative v (ckHomogeneousComponent (d + 1) (CKPolynomial.tmul a p)) =
        ckHomogeneousComponent d (ckPartialDerivative v (CKPolynomial.tmul a p))
      rw [ckHomogeneousComponent_tmul, ckPartialDerivative_tmul, ckPartialDerivative_tmul,
        ckHomogeneousComponent_tmul, homogeneousComponent_pderiv]
  | add F G hF hG => simp only [map_add, hF, hG]

/-- The degree-`0` component is constant: every partial derivative kills it. -/
theorem ckPartialDerivative_ckHomogeneousComponent_zero (v : Option (Fin n))
    (F : CKPolynomial n) :
    ckPartialDerivative v (ckHomogeneousComponent 0 F) = 0 := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change ckPartialDerivative v (ckHomogeneousComponent 0 (CKPolynomial.tmul a p)) = 0
      rw [ckHomogeneousComponent_tmul, ckPartialDerivative_tmul, homogeneousComponent_zero,
        pderiv_C]
      exact TensorProduct.tmul_zero _ _
  | add F G hF hG => simp only [map_add, hF, hG, add_zero]

/-- The spatial Dirac operator lowers the index. -/
theorem ckSpatialDirac_ckHomogeneousComponent_succ (d : ℕ) (F : CKPolynomial n) :
    ckSpatialDirac (ckHomogeneousComponent (d + 1) F) =
      ckHomogeneousComponent d (ckSpatialDirac F) := by
  simp only [ckSpatialDirac_eq_sum, map_sum, map_smul, ckSpatialPartialDerivative,
    ckPartialDerivative_ckHomogeneousComponent_succ]

/-- **The CK operator lowers the index**: `(∂₀ + D)(F_{d+1}) = ((∂₀ + D)F)_d`. -/
theorem ckDirac_ckHomogeneousComponent_succ (d : ℕ) (F : CKPolynomial n) :
    ckDirac (ckHomogeneousComponent (d + 1) F) = ckHomogeneousComponent d (ckDirac F) := by
  rw [ckDirac, ckDirac, map_add, ckSpatialDirac_ckHomogeneousComponent_succ, ckTimeDerivative,
    ckPartialDerivative_ckHomogeneousComponent_succ]

/-- The CK operator kills the degree-`0` component. -/
theorem ckDirac_ckHomogeneousComponent_zero (F : CKPolynomial n) :
    ckDirac (ckHomogeneousComponent 0 F) = 0 := by
  rw [ckDirac, ckSpatialDirac_eq_sum, ckTimeDerivative,
    ckPartialDerivative_ckHomogeneousComponent_zero]
  simp only [ckSpatialPartialDerivative, ckPartialDerivative_ckHomogeneousComponent_zero,
    smul_zero, Finset.sum_const_zero, add_zero]

/-- **The homogeneous components of a monogenic polynomial are monogenic.** -/
theorem ckDirac_ckHomogeneousComponent_of_ckDirac_eq_zero {F : CKPolynomial n}
    (hF : ckDirac F = 0) (d : ℕ) : ckDirac (ckHomogeneousComponent d F) = 0 := by
  rcases d with _ | d
  · exact ckDirac_ckHomogeneousComponent_zero F
  · rw [ckDirac_ckHomogeneousComponent_succ, hF, map_zero]

/-- **A polynomial of degree `≤ κ` is the sum of its components of degree `≤ κ`**; "degree
`≤ κ`" is read as: the components of degree `> κ` vanish. -/
theorem eq_sum_ckHomogeneousComponent {F : CKPolynomial n} {κ : ℕ}
    (hκ : ∀ d, κ < d → ckHomogeneousComponent d F = 0) :
    F = ∑ d ∈ Finset.range (κ + 1), ckHomogeneousComponent d F := by
  obtain ⟨N, hN⟩ := exists_sum_ckHomogeneousComponent F
  have h := hN (max N κ) (le_max_left _ _)
  have hz : ∑ d ∈ Finset.Ico (κ + 1) (max N κ + 1), ckHomogeneousComponent d F = 0 :=
    Finset.sum_eq_zero fun d hd => hκ d (by simp at hd; omega)
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (le_max_right N κ)), hz, add_zero] at h
  exact h.symm

/-- The degree-`0` component is a constant `a ⊗ 1`. -/
theorem exists_ckHomogeneousComponent_zero_eq_tmul (F : CKPolynomial n) :
    ∃ a, ckHomogeneousComponent 0 F = CKPolynomial.tmul a 1 := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      refine ⟨p.coeff 0 • a, ?_⟩
      change ckHomogeneousComponent 0 (CKPolynomial.tmul a p) = _
      rw [ckHomogeneousComponent_tmul, homogeneousComponent_zero, ← mul_one (C (p.coeff 0)),
        C_mul', CKPolynomial.tmul, CKPolynomial.tmul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
  | add F G hF hG =>
      obtain ⟨a, ha⟩ := hF
      obtain ⟨b, hb⟩ := hG
      exact ⟨a + b, by rw [map_add, ha, hb, CKPolynomial.tmul, CKPolynomial.tmul,
        CKPolynomial.tmul, TensorProduct.add_tmul]⟩

/-- **A monogenic polynomial of degree `κ` is a sum `P₀ + ⋯ + P_κ` of homogeneous monogenic
polynomials**, `P_d` of degree `d` ([Pen13, p. 3]); "degree `κ`" is read as: the components of
degree `> κ` vanish. -/
theorem eq_sum_ckHomogeneousComponent_of_ckDirac_eq_zero {F : CKPolynomial n} {κ : ℕ}
    (hF : ckDirac F = 0) (hκ : ∀ d, κ < d → ckHomogeneousComponent d F = 0) :
    F = ∑ d ∈ Finset.range (κ + 1), ckHomogeneousComponent d F ∧
      ∀ d, ckHomogeneousComponent d F ∈ homogeneousCKSubmodule n d ∧
        ckDirac (ckHomogeneousComponent d F) = 0 :=
  ⟨eq_sum_ckHomogeneousComponent hκ, fun d => ⟨ckHomogeneousComponent_mem d F,
    ckDirac_ckHomogeneousComponent_of_ckDirac_eq_zero hF d⟩⟩

end CliffordAnalysis
