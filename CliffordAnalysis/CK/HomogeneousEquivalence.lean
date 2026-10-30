/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.HomogeneousExtension

/-!
# Fixed-degree Cauchy–Kovalevskaya equivalence

Boundary evaluation preserves total homogeneous degree: setting `x₀ = 0`
sends a homogeneous CK polynomial of degree `d` to a homogeneous spatial
polynomial of degree `d` (possibly zero).  Combining this with homogeneous
preservation of CK extension and polynomial CK uniqueness yields a degree-wise
real-linear equivalence.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Evaluating a homogeneous scalar CK polynomial at `x₀ = 0` preserves its
total homogeneous degree. -/
theorem ckBoundaryScalarEval_isHomogeneous
    {n d : ℕ} {p : MvPolynomial (Option (Fin n)) ℝ}
    (hp : p.IsHomogeneous d) :
    (ckBoundaryScalarEval n p).IsHomogeneous d := by
  change
    (MvPolynomial.aeval (ckBoundaryScalarAssignment n) p).IsHomogeneous d
  have h := hp.aeval (ckBoundaryScalarAssignment n) (fun v => by
    cases v with
    | none =>
        simpa [ckBoundaryScalarAssignment] using
          (MvPolynomial.isHomogeneous_zero (σ := Fin n) ℝ 1)
    | some i =>
        simpa [ckBoundaryScalarAssignment] using
          (MvPolynomial.isHomogeneous_X (R := ℝ) i))
  simpa using h

/-- Boundary evaluation sends a total-degree homogeneous CK polynomial to the
same homogeneous degree in the spatial boundary polynomial space. -/
theorem ckBoundaryEval_mem_homogeneous
    {n d : ℕ} {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n d) :
    ckBoundaryEval F ∈ homogeneousCliffordSubmodule n d := by
  rcases hF with ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [map_add, map_add]
      exact (homogeneousCliffordSubmodule n d).add_mem hx hy
  | tmul a p =>
      rw [homogeneousCKInclusion_tmul, ckBoundaryEval_tmul]
      exact CliffordPolynomial.tmul_mem_homogeneous a
        (ckBoundaryScalarEval_isHomogeneous p.2)

/-- Boundary evaluation restricted to homogeneous CK-monogenic degree `d`. -/
def homogeneousCKBoundaryEvalLinearMap
    {n d : ℕ} :
    ↥(homogeneousCKMonogenicSubmodule n d) →ₗ[ℝ]
      HomogeneousCliffordPolynomial n d where
  toFun F :=
    ⟨ckBoundaryEval F.1,
      ckBoundaryEval_mem_homogeneous
        ((mem_homogeneousCKMonogenicSubmodule F.1).mp F.2).1⟩
  map_add' F G := by
    apply Subtype.ext
    exact ((ckBoundaryEval (n := n)).restrictScalars ℝ).map_add F.1 G.1
  map_smul' c F := by
    apply Subtype.ext
    exact ((ckBoundaryEval (n := n)).restrictScalars ℝ).map_smul c F.1

/-- The degree-restricted boundary evaluation has `ckBoundaryEval` as its underlying value,
by `rfl`: bundling only attaches the degree proof. -/
@[simp]
theorem homogeneousCKBoundaryEvalLinearMap_apply
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    (homogeneousCKBoundaryEvalLinearMap F).1 = ckBoundaryEval F.1 :=
  rfl

/-- Boundary evaluation is a left inverse to homogeneous CK extension. -/
@[simp]
theorem homogeneousCKBoundaryEval_homogeneousCKExtension
    {n d : ℕ} (f : HomogeneousCliffordPolynomial n d) :
    homogeneousCKBoundaryEvalLinearMap
        (homogeneousCKExtensionLinearMap f) = f := by
  apply Subtype.ext
  exact ckBoundaryEval_ckExtension f.1

/-- Homogeneous CK extension is a left inverse to boundary evaluation on the
homogeneous CK-monogenic subspace. -/
@[simp]
theorem homogeneousCKExtension_homogeneousCKBoundaryEval
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    homogeneousCKExtensionLinearMap
        (homogeneousCKBoundaryEvalLinearMap F) = F := by
  apply Subtype.ext
  change ckExtension (ckBoundaryEval F.1) = F.1
  exact (eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F.1
    ((mem_homogeneousCKMonogenicSubmodule F.1).mp F.2).2).symm

/-- The degree-wise real-linear Cauchy–Kovalevskaya equivalence. -/
noncomputable def homogeneousCKExtensionLinearEquiv
    (n d : ℕ) :
    HomogeneousCliffordPolynomial n d ≃ₗ[ℝ]
      ↥(homogeneousCKMonogenicSubmodule n d) where
  toFun := homogeneousCKExtensionLinearMap
  invFun := homogeneousCKBoundaryEvalLinearMap
  left_inv := homogeneousCKBoundaryEval_homogeneousCKExtension
  right_inv := homogeneousCKExtension_homogeneousCKBoundaryEval
  map_add' := by
    intro f g
    exact homogeneousCKExtensionLinearMap.map_add f g
  map_smul' := by
    intro c f
    exact homogeneousCKExtensionLinearMap.map_smul c f

/-- The degree-wise CK equivalence has the same underlying value as
`homogeneousCKExtensionLinearMap`, by `rfl`: assembling a `LinearEquiv` from the two
inverse laws changes no value. -/
@[simp]
theorem homogeneousCKExtensionLinearEquiv_apply
    {n d : ℕ} (f : HomogeneousCliffordPolynomial n d) :
    (homogeneousCKExtensionLinearEquiv n d f).1 = ckExtension f.1 :=
  rfl

/-- The inverse of the degree-wise CK equivalence is boundary evaluation, by `rfl`: it is
the `invFun` field of the equivalence. -/
@[simp]
theorem homogeneousCKExtensionLinearEquiv_symm_apply
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    ((homogeneousCKExtensionLinearEquiv n d).symm F).1 =
      ckBoundaryEval F.1 :=
  rfl

end CliffordAnalysis
