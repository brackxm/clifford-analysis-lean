/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Equivalence
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Linear Cauchy–Kovalevskaya equivalence

The polynomial CK theorem is not only a bijection: over the real scalars,
the CK equation cuts out a linear subspace and boundary evaluation is a linear
isomorphism from that subspace to the boundary-polynomial space. Its inverse
therefore gives the linear form of the CK extension theorem and allows bases to
be transported to polynomial monogenic solutions.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The spatial CK Dirac operator commutes with real scalar multiplication. -/
theorem ckSpatialDirac_real_smul
    {n : ℕ} (c : ℝ) (f : CKPolynomial n) :
    ckSpatialDirac (c • f) = c • ckSpatialDirac f := by
  rw [ckSpatialDirac_eq_sum, ckSpatialDirac_eq_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hpartial :
      ckSpatialPartialDerivative i (c • f) =
        c • ckSpatialPartialDerivative i f :=
    ((ckSpatialPartialDerivative (n := n) i).restrictScalars ℝ).map_smul c f
  rw [hpartial]
  exact (smul_comm c
    (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
    (ckSpatialPartialDerivative i f)).symm

/-- The full CK Dirac operator commutes with real scalar multiplication. -/
theorem ckDirac_real_smul
    {n : ℕ} (c : ℝ) (f : CKPolynomial n) :
    ckDirac (c • f) = c • ckDirac f := by
  unfold ckDirac
  have htime :
      ckTimeDerivative (c • f) = c • ckTimeDerivative f :=
    ((ckTimeDerivative (n := n)).restrictScalars ℝ).map_smul c f
  rw [htime, ckSpatialDirac_real_smul, smul_add]

/-- The polynomial CK Dirac operator bundled as a real-linear map. -/
def ckDiracRealLinearMap {n : ℕ} :
    CKPolynomial n →ₗ[ℝ] CKPolynomial n where
  toFun := ckDirac
  map_add' := ckDirac_add
  map_smul' := ckDirac_real_smul

/-- The bundled and unbundled CK Dirac operators agree, by `rfl`: `ckDirac` is the `toFun`
field of `ckDiracRealLinearMap`.  The content of the bundling is in the fields
`ckDirac_add` and `ckDirac_real_smul`. -/
@[simp]
theorem ckDiracRealLinearMap_apply
    {n : ℕ} (f : CKPolynomial n) :
    ckDiracRealLinearMap f = ckDirac f :=
  rfl

/-- The real subspace of polynomial CK-monogenic solutions. -/
def ckMonogenicSubmodule (n : ℕ) : Submodule ℝ (CKPolynomial n) :=
  LinearMap.ker (ckDiracRealLinearMap (n := n))

/-- Membership unfolding, true by `rfl`: `ckMonogenicSubmodule` is *defined* as the kernel
of `ckDiracRealLinearMap`. -/
@[simp]
theorem mem_ckMonogenicSubmodule
    {n : ℕ} {F : CKPolynomial n} :
    F ∈ ckMonogenicSubmodule n ↔ ckDirac F = 0 := by
  rfl

/-- Boundary evaluation, regarded as a real-linear map. -/
def ckBoundaryEvalRealLinearMap {n : ℕ} :
    CKPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  (ckBoundaryEval (n := n)).restrictScalars ℝ

/-- Restricting the scalars of boundary evaluation changes no value; true by `rfl`. -/
@[simp]
theorem ckBoundaryEvalRealLinearMap_apply
    {n : ℕ} (F : CKPolynomial n) :
    ckBoundaryEvalRealLinearMap F = ckBoundaryEval F :=
  rfl

/-- Boundary evaluation commutes with real scalar multiplication. -/
theorem ckBoundaryEval_real_smul
    {n : ℕ} (c : ℝ) (F : CKPolynomial n) :
    ckBoundaryEval (c • F) = c • ckBoundaryEval F :=
  (ckBoundaryEvalRealLinearMap (n := n)).map_smul c F

/-- Boundary evaluation restricted to polynomial CK-monogenic solutions. -/
def ckBoundaryEvalMonogenicLinearMap (n : ℕ) :
    ckMonogenicSubmodule n →ₗ[ℝ] CliffordPolynomial n :=
  (ckBoundaryEvalRealLinearMap (n := n)).domRestrict (ckMonogenicSubmodule n)

/-- Restricting boundary evaluation to the CK-monogenic subspace changes no value; true by
`rfl`, since the map is a `domRestrict`. -/
@[simp]
theorem ckBoundaryEvalMonogenicLinearMap_apply
    {n : ℕ} (F : ckMonogenicSubmodule n) :
    ckBoundaryEvalMonogenicLinearMap n F = ckBoundaryEval F.1 :=
  rfl

/-- Boundary evaluation is injective on polynomial CK-monogenic solutions. -/
theorem ckBoundaryEvalMonogenicLinearMap_injective
    (n : ℕ) :
    Function.Injective (ckBoundaryEvalMonogenicLinearMap n) := by
  intro F G hboundary
  apply Subtype.ext
  apply eq_of_ckDirac_eq_zero_of_ckBoundaryEval_eq
  · exact (mem_ckMonogenicSubmodule.mp F.2)
  · exact (mem_ckMonogenicSubmodule.mp G.2)
  · exact hboundary

/-- Boundary evaluation is surjective from polynomial CK-monogenic solutions. -/
theorem ckBoundaryEvalMonogenicLinearMap_surjective
    (n : ℕ) :
    Function.Surjective (ckBoundaryEvalMonogenicLinearMap n) := by
  intro f
  refine ⟨⟨ckExtension f, ?_⟩, ?_⟩
  · exact mem_ckMonogenicSubmodule.mpr (ckDirac_ckExtension f)
  · exact ckBoundaryEval_ckExtension f

/-- Boundary evaluation is a real-linear equivalence from polynomial
CK-monogenic solutions to boundary polynomials. -/
noncomputable def ckBoundaryLinearEquiv (n : ℕ) :
    ckMonogenicSubmodule n ≃ₗ[ℝ] CliffordPolynomial n :=
  LinearEquiv.ofBijective (ckBoundaryEvalMonogenicLinearMap n)
    ⟨ckBoundaryEvalMonogenicLinearMap_injective n,
      ckBoundaryEvalMonogenicLinearMap_surjective n⟩

/-- The boundary equivalence has boundary evaluation as its underlying value, by `rfl`:
`LinearEquiv.ofBijective` changes no value.  The content is the bijectivity supplied by
`ckBoundaryEvalMonogenicLinearMap_injective` and `..._surjective`. -/
@[simp]
theorem ckBoundaryLinearEquiv_apply
    {n : ℕ} (F : ckMonogenicSubmodule n) :
    ckBoundaryLinearEquiv n F = ckBoundaryEval F.1 :=
  rfl

/-- The inverse linear equivalence, from boundary polynomials to polynomial
CK-monogenic solutions. -/
noncomputable def ckExtensionLinearEquiv (n : ℕ) :
    CliffordPolynomial n ≃ₗ[ℝ] ckMonogenicSubmodule n :=
  (ckBoundaryLinearEquiv n).symm

/-- The inverse linear equivalence agrees with the previously constructed
finite CK extension. -/
@[simp]
theorem ckExtensionLinearEquiv_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    (ckExtensionLinearEquiv n f).1 = ckExtension f := by
  apply ckExtension_unique f (ckExtensionLinearEquiv n f).1
  · exact mem_ckMonogenicSubmodule.mp (ckExtensionLinearEquiv n f).2
  · change ckBoundaryEval ((ckBoundaryLinearEquiv n).symm f).1 = f
    change ckBoundaryLinearEquiv n ((ckBoundaryLinearEquiv n).symm f) = f
    exact (ckBoundaryLinearEquiv n).apply_symm_apply f

/-- The canonical finite CK extension is additive. -/
theorem ckExtension_add
    {n : ℕ} (f g : CliffordPolynomial n) :
    ckExtension (f + g) = ckExtension f + ckExtension g := by
  calc
    ckExtension (f + g) = (ckExtensionLinearEquiv n (f + g)).1 :=
      (ckExtensionLinearEquiv_apply (n := n) (f + g)).symm
    _ = ((ckExtensionLinearEquiv n f) + (ckExtensionLinearEquiv n g)).1 :=
      congrArg Subtype.val ((ckExtensionLinearEquiv n).map_add f g)
    _ = (ckExtensionLinearEquiv n f).1 + (ckExtensionLinearEquiv n g).1 := rfl
    _ = ckExtension f + ckExtension g := by
      rw [ckExtensionLinearEquiv_apply, ckExtensionLinearEquiv_apply]

/-- The canonical finite CK extension of the zero boundary datum vanishes. -/
@[simp]
theorem ckExtension_zero
    (n : ℕ) :
    ckExtension (0 : CliffordPolynomial n) = 0 := by
  calc
    ckExtension (0 : CliffordPolynomial n) = (ckExtensionLinearEquiv n 0).1 :=
      (ckExtensionLinearEquiv_apply (n := n) 0).symm
    _ = ((0 : ckMonogenicSubmodule n) : CKPolynomial n) :=
      congrArg Subtype.val (map_zero (ckExtensionLinearEquiv n))
    _ = 0 := rfl

/-- The canonical finite CK extension commutes with real scalar multiplication. -/
theorem ckExtension_real_smul
    {n : ℕ} (c : ℝ) (f : CliffordPolynomial n) :
    ckExtension (c • f) = c • ckExtension f := by
  calc
    ckExtension (c • f) = (ckExtensionLinearEquiv n (c • f)).1 :=
      (ckExtensionLinearEquiv_apply (n := n) (c • f)).symm
    _ = (c • ckExtensionLinearEquiv n f).1 :=
      congrArg Subtype.val ((ckExtensionLinearEquiv n).map_smul c f)
    _ = c • (ckExtensionLinearEquiv n f).1 := rfl
    _ = c • ckExtension f := by rw [ckExtensionLinearEquiv_apply]

/-- The finite CK extension as a real-linear map into the ambient CK
polynomial space. -/
def ckExtensionRealLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[ℝ] CKPolynomial n :=
  (ckMonogenicSubmodule n).subtype.comp (ckExtensionLinearEquiv n).toLinearMap

@[simp]
theorem ckExtensionRealLinearMap_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    ckExtensionRealLinearMap f = ckExtension f := by
  exact ckExtensionLinearEquiv_apply f

/-- The finite CK extension is injective. -/
theorem ckExtensionRealLinearMap_injective
    (n : ℕ) :
    Function.Injective (ckExtensionRealLinearMap (n := n)) := by
  intro f g h
  have hboundary := congrArg (ckBoundaryEval (n := n)) h
  simpa using hboundary

/-- The kernel of the finite CK extension is trivial. -/
theorem ckExtensionRealLinearMap_ker
    (n : ℕ) :
    LinearMap.ker (ckExtensionRealLinearMap (n := n)) = ⊥ := by
  ext f
  constructor
  · intro hf
    have hzero : ckExtension f = 0 := by
      simpa only [LinearMap.mem_ker, ckExtensionRealLinearMap_apply] using hf
    have hboundary := congrArg (ckBoundaryEval (n := n)) hzero
    have hfzero : f = 0 := by simpa using hboundary
    simp [hfzero]
  · intro hf
    have hfzero : f = 0 := by simpa using hf
    subst f
    exact (LinearMap.ker (ckExtensionRealLinearMap (n := n))).zero_mem

/-- The range of the finite CK extension is exactly the real subspace of
polynomial CK-monogenic solutions. -/
theorem ckExtensionRealLinearMap_range
    (n : ℕ) :
    LinearMap.range (ckExtensionRealLinearMap (n := n)) =
      ckMonogenicSubmodule n := by
  ext F
  constructor
  · rintro ⟨f, rfl⟩
    rw [ckExtensionRealLinearMap_apply]
    exact mem_ckMonogenicSubmodule.mpr (ckDirac_ckExtension f)
  · intro hF
    refine ⟨ckBoundaryEval F, ?_⟩
    rw [ckExtensionRealLinearMap_apply]
    exact (eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F
      (mem_ckMonogenicSubmodule.mp hF)).symm

/-- Any real basis of boundary polynomials transports canonically to a real
basis of polynomial CK-monogenic solutions. -/
noncomputable def ckExtensionBasis
    {n : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (CliffordPolynomial n)) :
    Module.Basis ι ℝ (ckMonogenicSubmodule n) :=
  b.map (ckExtensionLinearEquiv n)

/-- A transported basis vector is the finite CK extension of the corresponding
boundary basis vector. -/
@[simp]
theorem ckExtensionBasis_apply
    {n : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (CliffordPolynomial n)) (i : ι) :
    (ckExtensionBasis b i).1 = ckExtension (b i) := by
  change (ckExtensionLinearEquiv n (b i)).1 = ckExtension (b i)
  exact ckExtensionLinearEquiv_apply (b i)

end CliffordAnalysis
