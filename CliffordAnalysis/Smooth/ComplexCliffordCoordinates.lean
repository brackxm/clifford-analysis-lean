/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.Basic
public import CliffordAnalysis.Polynomial.ComplexCliffordInner
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `ℂ_m` in coordinates, with the left and right Clifford multiplications

`ℂ_m = ℂ ⊗ ℝ_{0,m}` is modelled by its monomial coordinates `(x_A)_{A ⊆ {1, …, m}}`, the complex
Hilbert space `CliffordCoordVec m = EuclideanSpace ℂ (Finset (Fin m))` with
`⟪x, y⟫ = ∑_A conj(x_A) y_A = [x̄ y]₀` ([DSS92, I.3.3.2], `complexCliffordCoord_empty_conj_mul`):

* `cliffordC` — `ℝ_{0,m} → ℂ_m`, `a ↦ (a_A)_A`; `inner_cliffordC` — `⟪a, b⟫ = [ā b]₀`;
* `cliffordMulC`, `cliffordMulRightC` — **left and right multiplication** by `b ∈ ℝ_{0,m}` as
  complex-linear maps, with `b (a c) = (b a) c` (`cliffordMulC_cliffordC`, `cliffordMulC_mul`,
  `cliffordMulRightC_cliffordC`, `cliffordMulRightC_mul`) and `cliffordMulC_comm_cliffordMulRightC`;
  `cliffordMulRightCC` — right multiplication by `λ = ∑_B λ_B e_B ∈ ℂ_m`;
* `inner_cliffordMulC` — `⟪b x, y⟫ = ⟪x, b̄ y⟫`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace CliffordAnalysis

/-- `ℂ_m = ℂ ⊗ ℝ_m` in its monomial coordinates `(x_S)_{S ⊆ {1, …, m}}`, with the norm
`|x|² = ∑_S |x_S|²` of [DSS92, I.3.3.2] (`complexCliffordCoord_empty_conj_mul_self`). -/
abbrev CliffordCoordVec (m : ℕ) := EuclideanSpace ℂ (Finset (Fin m))

variable {m : ℕ}

/-- The real Clifford algebra `ℝ_{0,m}` in `ℂ_m`: `a ↦ (a_A)_A`. -/
def cliffordC (m : ℕ) : EuclideanCliffordAlgebra m →ₗ[ℝ] CliffordCoordVec m where
  toFun a := WithLp.toLp 2 fun A => ((euclideanCliffordCoordinateEquiv m a A : ℝ) : ℂ)
  map_add' a b := by ext A; simp
  map_smul' r a := by ext A; simp [Complex.real_smul]

theorem cliffordC_apply (a : EuclideanCliffordAlgebra m) (A : Finset (Fin m)) :
    cliffordC m a A = ((euclideanCliffordCoordinateEquiv m a A : ℝ) : ℂ) := rfl

theorem cliffordC_injective : Function.Injective (cliffordC m) := fun a b h => by
  refine (euclideanCliffordCoordinateEquiv m).injective (funext fun A => ?_)
  have := congrArg (fun w : CliffordCoordVec m => w A) h
  simpa [cliffordC_apply] using this

theorem cliffordC_basis (A B : Finset (Fin m)) :
    cliffordC m (euclideanCliffordBasis m A) B = if A = B then 1 else 0 := by
  rw [cliffordC_apply, euclideanCliffordCoordinateEquiv_basis_apply]
  split_ifs <;> simp

/-- Every `w ∈ ℂ_m` is `∑_A w_A e_A`. -/
theorem eq_sum_cliffordC_basis (w : CliffordCoordVec m) :
    w = ∑ A, w A • cliffordC m (euclideanCliffordBasis m A) := by
  ext B
  simp [cliffordC_basis]

/-- Two complex-linear maps on `ℂ_m` agreeing on the real Clifford algebra agree. -/
theorem cliffordCoordVec_linearMap_ext {F : Type*} [AddCommGroup F] [Module ℂ F]
    {S T : CliffordCoordVec m →ₗ[ℂ] F} (h : ∀ a, S (cliffordC m a) = T (cliffordC m a)) : S = T := by
  ext w
  · rw [eq_sum_cliffordC_basis w, map_sum, map_sum]
    simp only [map_smul, h]

/-- `⟪a, b⟫ = [ā b]₀` for `a, b ∈ ℝ_{0,m}`. -/
theorem inner_cliffordC (a b : EuclideanCliffordAlgebra m) :
    ⟪cliffordC m a, cliffordC m b⟫_ℂ = (cliffordScalarCoord m (cliffordConj a * b) : ℂ) := by
  rw [cliffordScalarCoord_cliffordConj_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, cliffordC_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  push_cast
  refine Finset.sum_congr rfl fun A _ => ?_
  simp [euclideanCliffordCoordinateEquiv, mul_comm]

/-! ## Left and right multiplication -/

/-- **Left multiplication by `b ∈ ℝ_{0,m}`** on `ℂ_m`. -/
def cliffordMulC (b : EuclideanCliffordAlgebra m) : CliffordCoordVec m →L[ℂ] CliffordCoordVec m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ A, w A • cliffordC m (b * euclideanCliffordBasis m A)
      map_add' := fun w w' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [smul_smul, Finset.smul_sum] }

/-- **Right multiplication by `b ∈ ℝ_{0,m}`** on `ℂ_m`. -/
def cliffordMulRightC (b : EuclideanCliffordAlgebra m) :
    CliffordCoordVec m →L[ℂ] CliffordCoordVec m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ A, w A • cliffordC m (euclideanCliffordBasis m A * b)
      map_add' := fun w w' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [smul_smul, Finset.smul_sum] }

theorem cliffordMulC_apply (b : EuclideanCliffordAlgebra m) (w : CliffordCoordVec m) :
    cliffordMulC b w = ∑ A, w A • cliffordC m (b * euclideanCliffordBasis m A) := rfl

theorem cliffordMulRightC_apply (b : EuclideanCliffordAlgebra m) (w : CliffordCoordVec m) :
    cliffordMulRightC b w = ∑ A, w A • cliffordC m (euclideanCliffordBasis m A * b) := rfl

/-- `b (a) = b a`. -/
theorem cliffordMulC_cliffordC (b a : EuclideanCliffordAlgebra m) :
    cliffordMulC b (cliffordC m a) = cliffordC m (b * a) := by
  conv_rhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  rw [cliffordMulC_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [mul_smul_comm, map_smul, cliffordC_apply, Complex.coe_smul]
  rfl

/-- `(a) b = a b`. -/
theorem cliffordMulRightC_cliffordC (b a : EuclideanCliffordAlgebra m) :
    cliffordMulRightC b (cliffordC m a) = cliffordC m (a * b) := by
  conv_rhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  rw [cliffordMulRightC_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [smul_mul_assoc, map_smul, cliffordC_apply, Complex.coe_smul]
  rfl

theorem cliffordMulC_mul (b b' : EuclideanCliffordAlgebra m) :
    (cliffordMulC b).comp (cliffordMulC b') = cliffordMulC (b * b') := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulC_cliffordC, mul_assoc]

theorem cliffordMulRightC_mul (b b' : EuclideanCliffordAlgebra m) :
    (cliffordMulRightC b).comp (cliffordMulRightC b') = cliffordMulRightC (b' * b) := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulRightC_cliffordC, mul_assoc]

theorem cliffordMulRightC_cliffordMulRightC (b c : EuclideanCliffordAlgebra m) (v : CliffordCoordVec m) :
    cliffordMulRightC c (cliffordMulRightC b v) = cliffordMulRightC (b * c) v := by
  rw [← cliffordMulRightC_mul]; rfl

/-- Right multiplication by `1` is the identity. -/
theorem cliffordMulRightC_one :
    cliffordMulRightC (1 : EuclideanCliffordAlgebra m) = ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => by
    simp [cliffordMulRightC_cliffordC])

theorem cliffordMulRightC_one_apply (v : CliffordCoordVec m) :
    cliffordMulRightC (1 : EuclideanCliffordAlgebra m) v = v := by
  rw [cliffordMulRightC_one]; rfl

theorem cliffordMulC_one : cliffordMulC (1 : EuclideanCliffordAlgebra m) = ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulC_cliffordC]

/-- Left multiplication by an invertible `b` as a continuous linear equivalence. -/
def cliffordMulCEquiv {b c : EuclideanCliffordAlgebra m} (h1 : b * c = 1) (h2 : c * b = 1) :
    CliffordCoordVec m ≃L[ℂ] CliffordCoordVec m :=
  ContinuousLinearEquiv.equivOfInverse (cliffordMulC b) (cliffordMulC c)
    (fun v => by rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, h2, cliffordMulC_one]; rfl)
    (fun v => by rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, h1, cliffordMulC_one]; rfl)

/-- Right multiplication by an invertible `b` as a continuous linear equivalence. -/
def cliffordMulRightCEquiv {b c : EuclideanCliffordAlgebra m} (h1 : b * c = 1) (h2 : c * b = 1) :
    CliffordCoordVec m ≃L[ℂ] CliffordCoordVec m :=
  ContinuousLinearEquiv.equivOfInverse (cliffordMulRightC b) (cliffordMulRightC c)
    (fun v => by rw [cliffordMulRightC_cliffordMulRightC, h1, cliffordMulRightC_one_apply])
    (fun v => by rw [cliffordMulRightC_cliffordMulRightC, h2, cliffordMulRightC_one_apply])

theorem cliffordMulC_neg (b : EuclideanCliffordAlgebra m) : cliffordMulC (-b) = -cliffordMulC b := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulC_cliffordC]

theorem cliffordMulC_add (b c : EuclideanCliffordAlgebra m) :
    cliffordMulC (b + c) = cliffordMulC b + cliffordMulC c := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulC_cliffordC, add_mul]

theorem cliffordMulC_smul (r : ℝ) (b : EuclideanCliffordAlgebra m) :
    cliffordMulC (r • b) = (r : ℂ) • cliffordMulC b := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulC_cliffordC, Complex.coe_smul]

/-- Left and right multiplications commute. -/
theorem cliffordMulC_comm_cliffordMulRightC (b c : EuclideanCliffordAlgebra m) :
    (cliffordMulC b).comp (cliffordMulRightC c) = (cliffordMulRightC c).comp (cliffordMulC b) := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulC_cliffordC, cliffordMulRightC_cliffordC, mul_assoc]

/-- **Right multiplication by `λ = ∑_B λ_B e_B ∈ ℂ_m`**. -/
def cliffordMulRightCC (lam : CliffordCoordVec m) : CliffordCoordVec m →L[ℂ] CliffordCoordVec m :=
  ∑ B, lam B • cliffordMulRightC (euclideanCliffordBasis m B)

/-- Left multiplications commute with the right multiplications by `ℂ_m`. -/
theorem cliffordMulC_comm_cliffordMulRightCC (b : EuclideanCliffordAlgebra m)
    (lam : CliffordCoordVec m) :
    (cliffordMulC b).comp (cliffordMulRightCC lam) = (cliffordMulRightCC lam).comp (cliffordMulC b) := by
  ext1 w
  simp only [cliffordMulRightCC, ContinuousLinearMap.comp_apply, sum_apply,
    smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← ContinuousLinearMap.comp_apply, cliffordMulC_comm_cliffordMulRightC,
    ContinuousLinearMap.comp_apply]

/-- **`⟪b x, y⟫ = ⟪x, b̄ y⟫`**. -/
theorem inner_cliffordMulC (b : EuclideanCliffordAlgebra m) (x y : CliffordCoordVec m) :
    ⟪cliffordMulC b x, y⟫_ℂ = ⟪x, cliffordMulC (cliffordConj b) y⟫_ℂ := by
  rw [eq_sum_cliffordC_basis x, eq_sum_cliffordC_basis y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    cliffordMulC_cliffordC, inner_cliffordC, cliffordConj_mul, mul_assoc]

end CliffordAnalysis
