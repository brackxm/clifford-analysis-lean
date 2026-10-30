/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterMonomial
public import CliffordAnalysis.CK.HomogeneousExtension
public import CliffordAnalysis.CK.Uniqueness
public import CliffordAnalysis.Polynomial.RightModule

/-!
# The right Clifford-module structure on CK-monogenic polynomials

`CliffordAnalysis.Polynomial.RightModule` gives the spatial monogenic spaces their classical
right `Cl_{0,n}`-module structure.  This file does the same one variable up, for the
Cauchy–Kovalevskaya layer, which is where the Fueter monomials and bases live — and where the
right action is the one the literature actually uses, since a Fueter expansion is written
`F = ∑_α V_α a_α` with the Clifford coefficients on the **right**.

## Main results

* `ckRightMul a` — right multiplication on the Clifford tensor factor, commuting with the time
  derivative, the spatial derivatives, the spatial Dirac operator and hence with the full CK
  operator `∂₀ + D̲` (`ckRightMul_ckDirac`);
* `Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CKPolynomial n)`, with
  `ckMonogenicRightSubmodule` and `homogeneousCKMonogenicRightSubmodule` carrier-equal to the
  real submodules already in the library;
* `ckExtension_ckRightMul` — **the CK extension is right Clifford-linear**: `CK(f·a) = CK(f)·a`.
  This is proved from CK uniqueness rather than from the series, so it does not have to track
  how right multiplication changes the Dirac nilpotence index.

## Sides

As in the spatial case, `∂₀ + D̲` multiplies by the generators on the left, which is exactly why
the right action preserves its kernel.  No right CK operator and no right-monogenic theory is
defined here, and "CK-monogenic" continues to mean left.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-! ## Right multiplication on CK polynomials -/

/-- Right multiplication by a constant Clifford number on CK polynomials. -/
def ckRightMul {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    CKPolynomial n →ₗ[ℝ] CKPolynomial n :=
  LinearMap.rTensor (MvPolynomial (Option (Fin n)) ℝ) (LinearMap.mulRight ℝ a)

/-- Value on a pure tensor; true by `rfl`, since `ckRightMul` is *defined* as `rTensor` of
multiplication on the right. -/
@[simp]
theorem ckRightMul_tmul
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckRightMul a (CKPolynomial.tmul b p) = CKPolynomial.tmul (b * a) p :=
  rfl

/-- **`ckRightMul` really is multiplication on the right**, in the ring
`CKPolynomial n`, by the constant CK polynomial `a`.

Without this lemma `ckRightMul` would only be a name: it is *defined* as
`rTensor` of `mulRight` on the Clifford tensor factor, and nothing in that
definition says the result is a product in `CKPolynomial n`, let alone one with
the coefficient on the right.  Every "coefficients on the right" claim in the
Fueter expansion — `ckFueter_rightExpansion` and its classical restatements —
means what it says only through this identification.  It is the CK-side
analogue of `polynomialRightMul_eq_mul_ofClifford`. -/
theorem ckRightMul_eq_mul_const
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul a f = f * CKPolynomial.tmul a 1 := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      show CKPolynomial.tmul (b * a) p =
        (b ⊗ₜ[ℝ] p) * ((a ⊗ₜ[ℝ] 1) : CKPolynomial n)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add f g hf hg => simp [hf, hg, add_mul]

/-- Right multiplication by `1` is the identity. -/
@[simp]
theorem ckRightMul_one {n : ℕ} (f : CKPolynomial n) :
    ckRightMul 1 f = f := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => simp
  | add f g hf hg => simp [hf, hg]

/-- Right multiplications compose in the opposite order: the right-module law. -/
theorem ckRightMul_mul
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul (a * b) f = ckRightMul b (ckRightMul a f) := by
  induction f using TensorProduct.inductionOn with
  | tmul c p => simp [mul_assoc]
  | add f g hf hg => simp [hf, hg]

/-- Right multiplication is additive in the multiplier. -/
theorem ckRightMul_add_left
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul (a + b) f = ckRightMul a f + ckRightMul b f := by
  induction f using TensorProduct.inductionOn with
  | tmul c p => simp [mul_add, TensorProduct.add_tmul]
  | add f g hf hg =>
      simp only [map_add, hf, hg]
      abel

/-- Right multiplication by `0` is `0`. -/
@[simp]
theorem ckRightMul_zero_left {n : ℕ} (f : CKPolynomial n) :
    ckRightMul (0 : EuclideanCliffordAlgebra n) f = 0 := by
  induction f using TensorProduct.inductionOn with
  | tmul c p => simp
  | add f g hf hg => simp [hf, hg]

/-- The right action commutes with the left Clifford action. -/
theorem ckRightMul_smul
    {n : ℕ} (a c : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul a (c • f) = c • ckRightMul a f := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      rw [TensorProduct.smul_tmul']
      show CKPolynomial.tmul (c • b * a) p = c • CKPolynomial.tmul (b * a) p
      rw [TensorProduct.smul_tmul']
      simp [smul_eq_mul, mul_assoc]
  | add f g hf hg => simp [smul_add, hf, hg]

/-! ## Commutation with the CK operators -/

/-- Right multiplication commutes with the distinguished time derivative, which differentiates the
polynomial factor only. -/
theorem ckRightMul_ckTimeDerivative
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul a (ckTimeDerivative f) = ckTimeDerivative (ckRightMul a f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => simp
  | add f g hf hg => simp [hf, hg]

/-- Right multiplication commutes with the spatial coordinate derivatives, for the same reason. -/
theorem ckRightMul_ckSpatialPartialDerivative
    {n : ℕ} (i : Fin n) (a : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul a (ckSpatialPartialDerivative i f) =
      ckSpatialPartialDerivative i (ckRightMul a f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => simp
  | add f g hf hg => simp [hf, hg]

/-- Right multiplication commutes with the spatial Dirac operator, which multiplies by the
generators on the left. -/
theorem ckRightMul_ckSpatialDirac
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul a (ckSpatialDirac f) = ckSpatialDirac (ckRightMul a f) := by
  classical
  rw [ckSpatialDirac_eq_sum, ckSpatialDirac_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ckRightMul_smul, ckRightMul_ckSpatialPartialDerivative]

/-- **Right multiplication commutes with the CK operator** `∂₀ + D̲`, because both summands
multiply by constants on the left. -/
theorem ckRightMul_ckDirac
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    ckRightMul a (ckDirac f) = ckDirac (ckRightMul a f) := by
  rw [ckDirac, ckDirac, map_add, ckRightMul_ckTimeDerivative, ckRightMul_ckSpatialDirac]

/-- Right multiplication preserves the CK homogeneous degree. -/
theorem ckRightMul_mem_homogeneousCK
    {n d : ℕ} (a : EuclideanCliffordAlgebra n) {f : CKPolynomial n}
    (hf : f ∈ homogeneousCKSubmodule n d) :
    ckRightMul a f ∈ homogeneousCKSubmodule n d := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCKInclusion n d t = f := hf
  induction t using TensorProduct.inductionOn with
  | tmul b p =>
      rw [homogeneousCKInclusion_tmul, ckRightMul_tmul]
      exact CKPolynomial.tmul_mem_homogeneous (b * a) p.2
  | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂

/-! ## The right module structure -/

/-- CK polynomials as a right `Cl_{0,n}`-module; mathlib spells a right module as a module over
the opposite ring. -/
instance ckRightModule (n : ℕ) :
    Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CKPolynomial n) where
  smul a f := ckRightMul a.unop f
  one_smul f := ckRightMul_one f
  mul_smul a b f := ckRightMul_mul b.unop a.unop f
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul a b f := ckRightMul_add_left a.unop b.unop f
  zero_smul f := ckRightMul_zero_left f

/-- The right-module scalar action is right multiplication; true by `rfl`, since the instance is
*defined* by it. -/
@[simp]
theorem ck_op_smul_eq_ckRightMul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CKPolynomial n) :
    (MulOpposite.op a) • f = ckRightMul a f :=
  rfl

/-- The right action commutes with the real scalars, so the two module structures coexist. -/
instance ckRightSMulCommClass (n : ℕ) :
    SMulCommClass ℝ (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CKPolynomial n) where
  smul_comm r a f := (map_smul (ckRightMul a.unop) r f).symm

/-- **The CK-monogenic polynomials as a right `Cl_{0,n}`-module.** -/
def ckMonogenicRightSubmodule (n : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CKPolynomial n) where
  carrier := {f | f ∈ ckMonogenicSubmodule n}
  add_mem' hf hg := (ckMonogenicSubmodule n).add_mem hf hg
  zero_mem' := (ckMonogenicSubmodule n).zero_mem
  smul_mem' a f hf := by
    have hf' : ckDirac f = 0 := mem_ckMonogenicSubmodule.mp hf
    refine mem_ckMonogenicSubmodule.mpr ?_
    show ckDirac (ckRightMul a.unop f) = 0
    rw [← ckRightMul_ckDirac, hf', map_zero]

/-- The degree-`d` homogeneous CK-monogenic polynomials as a right `Cl_{0,n}`-module: the space
the Fueter basis spans, with the coefficients where the literature puts them. -/
def homogeneousCKMonogenicRightSubmodule (n d : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CKPolynomial n) where
  carrier := {f | f ∈ homogeneousCKMonogenicSubmodule n d}
  add_mem' hf hg := (homogeneousCKMonogenicSubmodule n d).add_mem hf hg
  zero_mem' := (homogeneousCKMonogenicSubmodule n d).zero_mem
  smul_mem' a f hf := by
    obtain ⟨hhom, hmono⟩ := (mem_homogeneousCKMonogenicSubmodule f).mp hf
    refine (mem_homogeneousCKMonogenicSubmodule _).mpr
      ⟨ckRightMul_mem_homogeneousCK a.unop hhom, ?_⟩
    have hmono' : ckDirac f = 0 := mem_ckMonogenicSubmodule.mp hmono
    refine mem_ckMonogenicSubmodule.mpr ?_
    show ckDirac (ckRightMul a.unop f) = 0
    rw [← ckRightMul_ckDirac, hmono', map_zero]

/-- Membership unfolding, true by `rfl`: the right submodule is *defined* with the carrier of the
real one. -/
@[simp]
theorem mem_ckMonogenicRightSubmodule {n : ℕ} (f : CKPolynomial n) :
    f ∈ ckMonogenicRightSubmodule n ↔ f ∈ ckMonogenicSubmodule n :=
  Iff.rfl

/-- Membership unfolding, true by `rfl`: the right submodule is *defined* with the carrier of the
real one. -/
@[simp]
theorem mem_homogeneousCKMonogenicRightSubmodule {n d : ℕ} (f : CKPolynomial n) :
    f ∈ homogeneousCKMonogenicRightSubmodule n d ↔
      f ∈ homogeneousCKMonogenicSubmodule n d :=
  Iff.rfl

/-! ## The CK extension is right Clifford-linear -/

/-- Boundary evaluation commutes with right multiplication: both act on separate tensor
factors. -/
theorem ckBoundaryEval_ckRightMul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (F : CKPolynomial n) :
    ckBoundaryEval (ckRightMul a F) = polynomialRightMul a (ckBoundaryEval F) := by
  induction F using TensorProduct.inductionOn with
  | tmul b p => simp
  | add F G hF hG => simp [hF, hG]

/-- **The Cauchy–Kovalevskaya extension is right Clifford-linear**: `CK(f·a) = CK(f)·a`.

Proved from CK uniqueness: `CK(f)·a` is CK-monogenic because right multiplication commutes with
`∂₀ + D̲`, and its boundary value is `f·a`, so it *is* the CK extension of `f·a`.  Going through
the defining finite series instead would require tracking how right multiplication changes the
Dirac nilpotence index, which it can. -/
theorem ckExtension_ckRightMul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    ckExtension (polynomialRightMul a f) = ckRightMul a (ckExtension f) := by
  refine (ckExtension_unique (polynomialRightMul a f) (ckRightMul a (ckExtension f)) ?_ ?_).symm
  · rw [← ckRightMul_ckDirac, ckDirac_ckExtension, map_zero]
  · rw [ckBoundaryEval_ckRightMul, ckBoundaryEval_ckExtension]

/-- **Every Fueter monomial is the basic one with its Clifford coefficient on the right**:
`F_{a,α} = F_{1,α}·a`.  The definition puts `a` on the left of the boundary datum; right
Clifford-linearity of the CK extension moves it to the right of the extension, which is the
form a Fueter expansion is written in. -/
theorem ckFueterMonomial_eq_ckRightMul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckFueterMonomial a α = ckRightMul a (ckFueterMonomial 1 α) := by
  rw [ckFueterMonomial, ckFueterMonomial, ← ckExtension_ckRightMul]
  congr 1
  show CliffordPolynomial.tmul a (MvPolynomial.monomial α 1) =
    polynomialRightMul a (CliffordPolynomial.tmul 1 (MvPolynomial.monomial α 1))
  rw [polynomialRightMul_tmul, one_mul]

/-- The Clifford coefficient of a Fueter monomial multiplies on the right, in the sense of the
right-module structure. -/
theorem ckFueterMonomial_eq_op_smul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckFueterMonomial a α = (MulOpposite.op a) • ckFueterMonomial 1 α :=
  ckFueterMonomial_eq_ckRightMul a α

end CliffordAnalysis
